import Route
import Distinguish

/-! Reduction of the original route theorem to the remaining VOA problems.
A presentation must index representatives up to isomorphism. The predicate
'allowed' must still be implemented for genuine cyclic orbifold extensions.
The reduction works uniformly for any such predicate. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.Moonshine VOA.LatGen

structure Obj where
  A : Type
  [add : AddCommGroup A]
  [modC : Module ℂ A]
  V : VertexOperatorAlgebra A

attribute [instance] Obj.add Obj.modC

def pack {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A) : Obj :=
  { A := A, V := V }

def Obj.quiet (X : Obj) := X.V.grading 1 = ⊥
def Obj.ss (X : Obj) := LieAlgebra.IsSemisimple ℂ (X.V.grading 1) ∧ ¬ X.quiet
def Obj.comm (X : Obj) := Comm X.V
def Obj.fin (X : Obj) := Finite (Aut X.V)
def Obj.groupIs (X : Obj) (G : Type) [Group G] := Nonempty (G ≃* Aut X.V)

abbrev Allowed := (X Y : Obj) → (g : Aut X.V) → ExtendsFixed g Y.V → Prop

def Step (allow : Allowed) (X : Obj) (n : ℕ) (Y : Obj) :=
  ∃ g : Aut X.V, g ≠ 1 ∧ 0 < orderOf g ∧ n = orderOf g ∧
    ∃ e : ExtendsFixed g Y.V, allow X Y g e

structure Family (T : Type) (M : Obj) where
  obj : T → Obj
  vacuum : ∀ x, (obj x).V.vacuum ≠ 0
  charge : T → ℕ
  charge_spec : ∀ x, (obj x).V.centralCharge = (charge x : ℂ)
  init : ℕ → T
  leech : T
  moon : T
  initial : ∀ m, obj (init m) = pack (start m)
  lattice : obj leech = pack leechVOA
  endpoint : obj moon = M
  allowed : Allowed

variable {T : Type} {M : Obj} (d : Family T M)

def Family.step (x : T) (n : ℕ) (y : T) := Step d.allowed (d.obj x) n (d.obj y)

def Family.world (G : Type) [Group G] : Route.World T where
  start := d.init
  leech := d.leech
  moon := d.moon
  charge := d.charge
  semisimple x := (d.obj x).ss
  quiet x := (d.obj x).quiet
  finiteSym x := (d.obj x).fin
  hasMonster x := (d.obj x).groupIs G
  step := d.step

theorem initial_charge (m : ℕ) : d.charge (d.init m) = 8*m := by
  apply Nat.cast_injective (R := ℂ)
  rw [← d.charge_spec,d.initial]
  exact charge_start m

theorem step_charge {x y n} (s : d.step x n y) : d.charge y = d.charge x := by
  obtain ⟨_,_,_,_,e,_⟩ := s
  apply Nat.cast_injective (R := ℂ)
  rw [← d.charge_spec,← d.charge_spec]
  exact preserve e (d.vacuum y)

theorem step_order {x y n} (s : d.step x n y) : 2 ≤ n := by
  obtain ⟨_,ne,pos,rfl,_,_⟩ := s
  exact nontrivial_order ne pos

theorem step_survival {x y n} (ss : (d.obj x).ss) (s : d.step x n y) :
    ¬ (d.obj y).quiet := by
  obtain ⟨_,_,pos,_,e,_⟩ := s
  exact semisimple_survives e pos ss.1 ss.2

def LatticeModel (X : Obj) :=
  ∃ (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef),
    0 < L.rank ∧ X.groupIs (Aut (latticeVOAGen L ev pd))

theorem lattice_not_finite {X : Obj} (h : LatticeModel X) : ¬ X.fin := by
  obtain ⟨L,ev,pd,r,⟨iso⟩⟩ := h
  have := lattice_infinite L ev pd r
  intro f
  have : Finite (Aut X.V) := f
  have : Finite (Aut (latticeVOAGen L ev pd)) := Finite.of_injective _ iso.injective
  exact not_finite (Aut (latticeVOAGen L ev pd))

def Split (d : Family T M) := ∀ x, d.charge x = 24 →
  (d.obj x).ss ∨ x = d.leech ∨ (d.obj x).quiet

theorem initial_ss (split : Split d) : (d.obj (d.init 3)).ss := by
  rcases split _ (initial_charge d 3) with ss | eq | q
  · exact ss
  · have h : (d.obj (d.init 3)).comm := by rw [eq,d.lattice]; exact leech_comm
    rw [d.initial] at h
    exact (start_noncomm h).elim
  · rw [d.initial] at q
    exact (lattice_current _ _ _ (by rw [e8_power_rank]; decide) q).elim

theorem finite_quiet (split : Split d) (x : T) (c : d.charge x = 24)
    (fin : (d.obj x).fin) : (d.obj x).quiet := by
  rcases split x c with s | eq | q
  · exact finite_semisimple_quiet _ fin s.1
  · rw [eq,d.lattice] at fin
    have := leech_infinite
    have : Finite (Aut leechVOA) := fin
    exact (not_finite (Aut leechVOA)).elim
  · exact q

/-- Each field is an open obligation here. In particular, existence of an
embedding does not by itself discharge the admissibility of either step. -/
structure Remaining (d : Family T M) : Prop where
  low : ∀ x, d.charge x = 8 ∨ d.charge x = 16 → LatticeModel (d.obj x)
  split : Split d
  fromLeech : ∀ {n y}, d.step d.leech n y → (d.obj y).quiet → y = d.moon
  fromMoon : ∀ {n y}, d.step d.moon n y → y = d.leech ∨ y = d.moon
  shift : d.step (d.init 3) 30 d.leech
  inversion : d.step d.leech 2 d.moon
  labels : ∀ {n}, d.step (d.init 3) n d.leech →
    ∃ r : ℕ, ∃ a : Route.Labels, 0 < r ∧ r * Route.period a ∣ n

variable {G : Type} [Group G]

theorem inputs (h : Remaining d) (fin : M.fin) (iso : M.groupIs G) :
    Route.Inputs (d.world G) where
  charge_start := initial_charge d
  preserve := step_charge d
  nontrivial := step_order d
  small x c := lattice_not_finite (h.low x c)
  finite_quiet := finite_quiet d h.split
  split24 := h.split
  start_ss := initial_ss d h.split
  ss_nonzero _ s := s.2
  leech_nonzero := by change ¬ (d.obj d.leech).quiet; rw [d.lattice]; exact leech_nonzero
  fixed_survives := step_survival d
  leech_zero := h.fromLeech
  moon_next := h.fromMoon
  shift := h.shift
  inversion := h.inversion
  return_labels := h.labels
  identification := by
    change (d.obj d.moon).fin ∧ (d.obj d.moon).groupIs G
    rw [d.endpoint]
    exact ⟨fin,iso⟩

def Optimum (d : Family T M) (G : Type) [Group G] :=
  (Route.Path d.step (d.init 3) [30,2] d.moon ∧ (d.obj d.moon).fin) ∧
  (∀ m ns y, 0 < m → Route.Path d.step (d.init m) ns y → (d.obj y).fin → 3 ≤ m) ∧
  (∀ ns y, Route.Path d.step (d.init 3) ns y → (d.obj y).fin →
    y = d.moon ∧ (d.obj y).groupIs G ∧ 2 ≤ ns.length) ∧
  (∀ n b x y, d.step (d.init 3) n x → d.step x b y → (d.obj y).fin →
    x = d.leech ∧ 30 ≤ n ∧ 2 ≤ b)

theorem reduce_route (h : Remaining d) (fin : M.fin) (iso : M.groupIs G) : Optimum d G :=
  Route.shortest_route _ (inputs d h fin iso)

#print axioms inputs
#print axioms reduce_route
end MonsterRoute
