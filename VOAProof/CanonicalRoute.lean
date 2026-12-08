import RouteMembers
import QuietInversion
import ShiftModels
import SimpleRoots
import Endpoint
import FiniteQuiet
import Rigidity24
import Reconstruction

/-! The route problem on the full, fixed quotient graph. There is no
parameter for a family, a step predicate, an endpoint, or a charge map.
Every remaining mathematical input is displayed below. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster Neighbour

theorem shift_cyclic (s : ShiftSectors) : Cyclic 30 shiftEmbedding := by
  obtain ⟨ζ,prim,parts⟩ := s
  exact ⟨by decide,shift_period,leechDual,ζ,prim,leech_dual_order,leech_dual_fixed,parts⟩

theorem constructed (m : ModuleInputs) (s : ShiftSectors) :
    Path (startAt 3) [30,2] moonPoint := by
  have first : Edge (startAt 3) 30 leechPoint :=
    ⟨_,_,initial_good 3,leech_good,rfl,rfl,principalShift,shiftEmbedding,shift_cyclic s⟩
  exact .cons first (.cons m.inversion (.nil m.inversion.members.2))

theorem moon_finite : FinSym moonPoint := finite_iff.mpr ConwayNorton.M8.finite_autVnat

theorem quiet_of_finite {x : Point} (mem : Member x) (fin : FinSym x) : Quiet x := by
  obtain ⟨X,h,rfl⟩ := mem
  exact quiet_iff.mpr (finite_quiet_strong X.V h.2.1 (finite_iff.mp fin))

theorem minimum_length_bound {ns y} (p : Path (startAt 3) ns y) (fin : FinSym y) :
    2 ≤ ns.length := two_needed p (quiet_of_finite p.members.2 fin)

def Charge24 : Prop :=
  ∀ X : Obj, Good X → X.V.centralCharge = 24 →
    X.ss ∨ Iso X (pack leechVOA) ∨ X.quiet

def LeechRecognition : Prop :=
  ∀ X : Obj, Good X → X.V.centralCharge = 24 → X.comm →
    Module.finrank ℂ (X.V.grading 1) = 24 → Nonempty (Inclusion leechVOA X.V)

/-- Uniqueness in the abelian branch, including the vertex products.
Neither theory has to be presented as a lattice theory. -/
theorem abelian_unique (X Y : Obj) (hx : Good X) (hy : Good Y)
    (cx : X.V.centralCharge = 24) (cy : Y.V.centralCharge = 24)
    (ax : X.comm) (ay : Y.comm)
    (dx : Module.finrank ℂ (X.V.grading 1) = 24)
    (dy : Module.finrank ℂ (Y.V.grading 1) = 24) : Iso X Y := by
  obtain ⟨F⟩ := frame_exists X.V hx.2.1 ax dx
  obtain ⟨G⟩ := frame_exists Y.V hy.2.1 ay dy
  obtain ⟨M⟩ := model_exists F hx.2.1 hx.2.2 cx
  obtain ⟨N⟩ := model_exists G hy.2.1 hy.2.2 cy
  obtain ⟨j,h⟩ := M.unique N
  exact ⟨j,h⟩

/-- The concrete Leech theory realizes the unique abelian case. -/
theorem recognize_leech : LeechRecognition := by
  intro X h c ab d
  have dim : Thermal.dims leechVOA 1 = 24 :=
    (matches_leech X h c d 1).symm.trans d
  obtain ⟨j,_⟩ := abelian_unique (pack leechVOA) X leech_good h leechVOA_centralCharge c
    leech_comm ab dim d
  exact ⟨j⟩

theorem classify_currents : Charge24 := by
  intro X h c
  rcases current_trichotomy X h c with q | ss | ⟨ab,d⟩
  · exact Or.inr (Or.inr q)
  · exact Or.inl ss
  · exact Or.inr (Or.inl ((leech_recognition h).mpr (recognize_leech X h c ab d)))

/-- It suffices to construct a conformal copy of Moonshine in each
current-free successor. Surjectivity follows from the character calculation. -/
structure QuietIdentifications : Prop where
  leech : ∀ {n} (Y : Obj), Good Y → Edge leechPoint n (point Y) → Y.quiet →
    Nonempty (Inclusion VnatVOA Y.V)
  moon : ∀ {n} (Y : Obj), Good Y → Edge moonPoint n (point Y) → Y.quiet →
    Nonempty (Inclusion VnatVOA Y.V)

theorem QuietIdentifications.afterLeech (id : QuietIdentifications) {n y}
    (e : Edge leechPoint n y) (q : Quiet y) : y = moonPoint := by
  obtain ⟨Y,h,rfl⟩ := e.members.2
  exact (moon_recognition h).mpr (id.leech Y h e (quiet_iff.mp q))

theorem QuietIdentifications.afterMoon (id : QuietIdentifications) {n y}
    (e : Edge moonPoint n y) (q : Quiet y) : y = moonPoint := by
  obtain ⟨Y,h,rfl⟩ := e.members.2
  exact (moon_recognition h).mpr (id.moon Y h e (quiet_iff.mp q))

/-- The remaining Lie conjugacy question. Once in these coordinates,
the character on all roots follows from the simple root lines. -/
def Coordinates : Prop :=
  ∀ g : Aut (start 3), 0 < orderOf g → ExtendsFixed g leechVOA →
    (∃ d, g = charG d) ∨
    ∃ (r : ℕ) (hr : 0 < r) (axis : Fin r → Fin 3) (p : Curr ≃ₗ⁅ℂ⁆ Curr),
      Function.Injective axis ∧ r ∣ orderOf g ∧
      (∀ a (ha : Alcove.B a a = 2) (j : Fin r),
        (act g ^ j.val) (p (vec (axis ⟨0,hr⟩) a ha)) = p (vec (axis j) a ha)) ∧
      SimpleReturn (axis ⟨0,hr⟩) (currentAction (g^r)) p

theorem copies_bound {m ns y} (pos : 0 < m)
    (p : Path (startAt m) ns y) (fin : FinSym y) : 3 ≤ m := by
  obtain ⟨Y,h,rfl⟩ := p.members.2
  have q := quiet_iff.mp (quiet_of_finite ⟨Y,h,rfl⟩ fin)
  have c : Y.V.centralCharge = (start m).centralCharge := p.charge _ _ rfl rfl h.1
  rw [charge_start] at c
  by_contra lt
  apply low_currents Y h _ q
  rw [c]
  have : m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl <;> norm_num

theorem quiet_blocks_ss {X Y : Obj} {n} (pos : 2 ≤ n) (e : Witness X Y n)
    (q : Quiet (point Y)) : ¬ X.ss := by
  obtain ⟨g,rfl,⟨j⟩⟩ := e
  exact fun a => semisimple_survives j (by omega) a.1 a.2 (quiet_iff.mp q)

theorem before_quiet {x y n} (e : Edge x n y)
    (charge : ∀ X, point X = x → X.V.vacuum ≠ 0 → X.V.centralCharge = 24)
    (q : Quiet y) : x = leechPoint ∨ Quiet x := by
  obtain ⟨X,h,rfl⟩ := e.members.1
  obtain ⟨Y,rfl⟩ := representative y
  rcases classify_currents X h (charge X rfl h.1) with ss | l | z
  · exact (quiet_blocks_ss e.order e.both.1 q ss).elim
  · exact Or.inl (same.mpr l)
  · exact Or.inr (quiet_iff.mpr z)

theorem from_moon (id : QuietIdentifications) {n y}
    (e : Edge moonPoint n y) : y = leechPoint ∨ y = moonPoint := by
  obtain ⟨Y,h,rfl⟩ := e.members.2
  have c : Y.V.centralCharge = VnatVOA.centralCharge := e.conserve h.1
  rcases classify_currents Y h (c.trans moon_charge) with ss | l | q
  · exact (quiet_blocks_ss e.order e.both.2 quiet_moon ss).elim
  · exact Or.inl (same.mpr l)
  · exact Or.inr (id.afterMoon e (quiet_iff.mpr q))

def At24 (x : Point) := ∀ X, point X = x → X.V.vacuum ≠ 0 → X.V.centralCharge = 24

theorem initial24 : At24 (startAt 3) := by
  intro X h _
  have c := (same.mp h).charge (start_strongFinite 3).vacuum_ne_zero
  exact c.trans (show (start 3).centralCharge = 24 by rw [charge_start]; norm_num)

theorem Edge.stays {x y n} (s : Edge x n y) (h : At24 x) : At24 y := by
  obtain ⟨X,hx,rfl⟩ := s.members.1
  intro Y eq nz
  rw [← eq] at s
  exact (s.conserve nz).trans (h X rfl hx.1)

theorem quiet_endpoint (id : QuietIdentifications) {x ns y}
    (p : Path x ns y) (c : At24 x) (initial : Quiet x → x = moonPoint) :
    Quiet y → y = moonPoint := by
  induction p with
  | nil => exact initial
  | cons e _ ih =>
    apply ih (e.stays c)
    intro q
    rcases before_quiet e c q with l | z
    · rw [l] at e
      exact id.afterLeech e q
    · rw [initial z] at e
      exact id.afterMoon e q

/-- The entire character, including all weight multiplicities, is
forced for any finite endpoint. No recognition input is used. -/
theorem endpoint_character {ns y} (p : Path (startAt 3) ns y) (fin : FinSym y) :
    ∃ Y, Good Y ∧ point Y = y ∧ MoonshineCharacter Y.V ∧
      (∀ n : ℕ, Thermal.dims Y.V n = Thermal.dims VnatVOA n) ∧
      Module.finrank ℂ (Y.V.grading 2) = 196884 := by
  obtain ⟨Y,h,rfl⟩ := p.members.2
  have c : Y.V.centralCharge = 24 :=
    (p.charge _ _ rfl rfl h.1).trans (initial24 _ rfl (start_strongFinite 3).vacuum_ne_zero)
  have q := finite_quiet_strong Y.V h.2.1 (finite_iff.mp fin)
  refine ⟨Y,h,rfl,moonshine_character Y.V h.2.1 h.2.2 c q,?_,
    all_weight_two Y.V h.2.1 h.2.2 c⟩
  intro n
  exact Nat.cast_injective (R := ℂ)
    (((character24 Y.V h.2.1 h.2.2 c q).2 n).trans (moon_dims n).symm)

/-- Any two-step solution has 24 commuting currents in the middle. -/
theorem middle_currents {a b y} {X : Obj} (h : Good X)
    (s : Edge (startAt 3) a (point X)) (t : Edge (point X) b y) (fin : FinSym y) :
    X.comm ∧ Module.finrank ℂ (X.V.grading 1) = 24 := by
  obtain ⟨Y,rfl⟩ := representative y
  rcases current_trichotomy X h (s.stays initial24 X rfl h.1) with q | ss | ab
  · exact (no_quiet_neighbor s (quiet_iff.mpr q)).elim
  · exact (quiet_blocks_ss t.order t.both.1 (quiet_of_finite t.members.2 fin) ss).elim
  · exact ab

/-- These are the actual simultaneous charges of the theory, with
the form obtained by polarizing the conformal weights. -/
def HasChargeLattice (X : Obj) : Prop :=
  ∃ (h : Good X) (c : X.V.centralCharge = 24) (F : Frame X.V),
    Frame.Geometry (F.lattice h.2.1 h.2.2 c) ∧
    (∃ e : leech.carrier ≃ₗ[ℤ] (F.lattice h.2.1 h.2.2 c).carrier,
      ∀ x y, (F.lattice h.2.1 h.2.2 c).form (e x) (e y) = leech.form x y) ∧
    ∃ b : Module.Basis (charges X.V) ℂ (ground X.V), ∀ i, Highest X.V i.val (b i).val

theorem has_charge_lattice {X : Obj} (h : Good X) (c : X.V.centralCharge = 24)
    (ab : X.comm) (d : Module.finrank ℂ (X.V.grading 1) = 24) : HasChargeLattice X := by
  obtain ⟨F⟩ := frame_exists X.V h.2.1 ab d
  exact ⟨h,c,F,F.lattice_geometry h.2.1 h.2.2 c,
    F.leech_isometry h.2.1 h.2.2 c,F.shell_basis h.2.1 h.2.2 c⟩

/-- The middle theory determines a rank-24 even positive lattice
with 196560 shortest vectors. Identifying the products is a further step. -/
theorem middle_structure {a b y} {X : Obj} (h : Good X)
    (s : Edge (startAt 3) a (point X)) (t : Edge (point X) b y) (fin : FinSym y) :
    X.comm ∧ Module.finrank ℂ (X.V.grading 1) = 24 ∧ Nonempty (Frame X.V) ∧
    Module.finrank ℂ (ground X.V) = 196560 ∧
    Submodule.span ℂ (charges X.V) = ⊤ ∧ HasChargeLattice X ∧
    ∀ n, Thermal.dims X.V n = Thermal.dims leechVOA n := by
  obtain ⟨ab,d⟩ := middle_currents h s t fin
  have c := s.stays initial24 X rfl h.1
  exact ⟨ab,d,frame_exists X.V h.2.1 ab d,ground_count h.2.1 h.2.2 c ab d,
    charges_span X.V h.2.1 h.2.2 c ab d,has_charge_lattice h c ab d,matches_leech X h c d⟩

/-- Record the actual intermediate points. A list of orders alone could
describe many different paths. The final point is recorded separately. -/
inductive Walk : Point → List (Point × ℕ) → Point → Prop where
  | nil {x} : Member x → Walk x [] x
  | cons {x y z n w} : Edge x n y → Walk y w z → Walk x ((x,n)::w) z

theorem Path.record {x ns y} (p : Path x ns y) :
    ∃ w, Walk x w y ∧ w.map Prod.snd = ns := by
  induction p with
  | nil m => exact ⟨[], .nil m, rfl⟩
  | cons e _ ih =>
    obtain ⟨w,t,rfl⟩ := ih
    exact ⟨_ , .cons e t, rfl⟩

def MoonProfile (x : Point) : Prop :=
  ∃ X, Good X ∧ point X = x ∧ X.quiet ∧
    ∀ n, Thermal.dims X.V n = Thermal.dims VnatVOA n

def LeechProfile (x : Point) : Prop :=
  ∃ X, Good X ∧ point X = x ∧ X.comm ∧ Module.finrank ℂ (X.V.grading 1) = 24 ∧
    Nonempty (Frame X.V) ∧ Module.finrank ℂ (ground X.V) = 196560 ∧
    Submodule.span ℂ (charges X.V) = ⊤ ∧ HasChargeLattice X ∧
    ∀ n, Thermal.dims X.V n = Thermal.dims leechVOA n

private theorem moon_profile {x} (c : At24 x) (m : Member x) (q : Quiet x) :
    MoonProfile x := by
  obtain ⟨X,h,rfl⟩ := m
  refine ⟨X,h,rfl,quiet_iff.mp q,fun n => Nat.cast_injective (R := ℂ) ?_⟩
  exact ((character24 X.V h.2.1 h.2.2 (c X rfl h.1) (quiet_iff.mp q)).2 n).trans
    (moon_dims n).symm

private theorem last_active {x w y} (p : Walk x w y) (c : At24 x) (q : Quiet y) :
    MoonProfile y ∧
    ((Quiet x ∧ ∀ z ∈ w, MoonProfile z.1) ∨
      ∃ pre a post, w = pre ++ a :: post ∧ LeechProfile a.1 ∧
        ∀ z ∈ post, MoonProfile z.1) := by
  induction p with
  | nil m => exact ⟨moon_profile c m q, Or.inl ⟨q,by simp⟩⟩
  | @cons x b y n w e _ ih =>
    obtain ⟨m,tail⟩ := ih (e.stays c) q
    refine ⟨m,?_⟩
    rcases tail with ⟨qb,all⟩ | ⟨pre,a,post,rfl,l,t⟩
    · by_cases qx : Quiet x
      · refine Or.inl ⟨qx,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact moon_profile c e.members.1 qx
        · exact all z hz
      refine Or.inr ⟨[],(x,n),w,rfl,?_,all⟩
      obtain ⟨X,h,rfl⟩ := e.members.1
      obtain ⟨B,rfl⟩ := representative b
      have ch := c X rfl h.1
      rcases current_trichotomy X h ch with z | ss | ⟨ab,d⟩
      · exact (qx (quiet_iff.mpr z)).elim
      · exact (quiet_blocks_ss e.order e.both.1 qb ss).elim
      · exact ⟨X,h,rfl,ab,d,frame_exists X.V h.2.1 ab d,ground_count h.2.1 h.2.2 ch ab d,
          charges_span X.V h.2.1 h.2.2 ch ab d,has_charge_lattice h ch ab d,matches_leech X h ch d⟩
    · exact Or.inr ⟨(x,n)::pre,a,post,rfl,l,t⟩

/-- On every recorded walk of any length to finite symmetry, the last
point with currents has the Leech profile. Every subsequent point has
the entire Moonshine character, even if its own symmetry is infinite. -/
theorem forced_passage {w y} (p : Walk (startAt 3) w y) (fin : FinSym y) :
    MoonProfile y ∧ ∃ pre a post, w = pre ++ a :: post ∧ LeechProfile a.1 ∧
      ∀ z ∈ post, MoonProfile z.1 := by
  have mem : Member y := by
    suffices ∀ {x w z}, Walk x w z → Member z from this p
    intro x w z t
    induction t with
    | nil m => exact m
    | cons _ _ ih => exact ih
  obtain ⟨m,t⟩ := last_active p initial24 (quiet_of_finite mem fin)
  exact ⟨m,t.resolve_left (fun h => not_quiet_start h.1)⟩

/-- Two successful walks have the same last theory with currents. -/
theorem LeechProfile.unique {x y} (a : LeechProfile x) (b : LeechProfile y) : x = y := by
  obtain ⟨X,h,rfl,ax,dx,_,_,_,⟨_,cx,_⟩,_⟩ := a
  obtain ⟨Y,k,rfl,ay,dy,_,_,_,⟨_,cy,_⟩,_⟩ := b
  exact same.mpr (abelian_unique X Y h k cx cy ax ay dx dy)

theorem common_passage {w y} (p : Walk (startAt 3) w y) (fin : FinSym y) :
    ∃! x, LeechProfile x ∧
      ∀ {w' y'}, Walk (startAt 3) w' y' → FinSym y' →
        ∃ pre n post, w' = pre ++ (x,n) :: post ∧ ∀ z ∈ post, MoonProfile z.1 := by
  obtain ⟨_,_,a,_,_,ha,_⟩ := forced_passage p fin
  refine ⟨a.1,⟨ha,?_⟩,fun _ h => h.1.unique ha⟩
  intro w' y' q f
  obtain ⟨_,pre,⟨x,n⟩,post,eq,h,t⟩ := forced_passage q f
  have e : x = a.1 := h.unique ha
  exact ⟨pre,n,post,e ▸ eq,t⟩

theorem forced_leech {w y}
    (p : Walk (startAt 3) w y) (fin : FinSym y) :
    ∃ pre n post, w = pre ++ (leechPoint,n) :: post ∧ ∀ z ∈ post, MoonProfile z.1 := by
  obtain ⟨_,pre,⟨x,n⟩,post,eq,h,t⟩ := forced_passage p fin
  obtain ⟨X,hX,e,ab,d,_,_,_,⟨_,c,_⟩,_⟩ := h
  have id : x = leechPoint := e.symm.trans (same.mpr ((leech_recognition hX).mpr
    (recognize_leech X hX c ab d)))
  exact ⟨pre,n,post,id ▸ eq,t⟩

/-- Both graded dimension sequences on every two-step solution are
forced. This is independent of existence of even one such solution. -/
theorem two_step_profiles {a b x y} (s : Edge (startAt 3) a x) (t : Edge x b y)
    (fin : FinSym y) :
    (∃ X, Good X ∧ point X = x ∧ X.comm ∧
      ∀ n, Thermal.dims X.V n = Thermal.dims leechVOA n) ∧
    (∃ Y, Good Y ∧ point Y = y ∧
      ∀ n, Thermal.dims Y.V n = Thermal.dims VnatVOA n) := by
  obtain ⟨X,h,rfl⟩ := s.members.2
  obtain ⟨ab,d⟩ := middle_currents h s t fin
  obtain ⟨Y,k,eq,_,dims,_⟩ := endpoint_character (.cons s (.cons t (.nil t.members.2))) fin
  exact ⟨⟨X,h,rfl,ab,matches_leech X h (s.stays initial24 X rfl h.1) d⟩,⟨Y,k,eq,dims⟩⟩

/-- In particular, no lattice character can improve the first order in
a two-step solution, even before recognizing the intermediate VOA. -/
theorem toral_first_order {a b y} {X : Obj} (h : Good X)
    (s : Edge (startAt 3) a (point X)) (t : Edge (point X) b y) (fin : FinSym y)
    (g : Aut (start 3)) (ord : orderOf g = a) (e : ExtendsFixed g X.V) (cyc : ToralCycle g) :
    30 ≤ a := by
  obtain ⟨r,l,hr,dvd⟩ := cycle_labels_of_comm e (middle_currents h s t fin).1 cyc
  rw [ord] at dvd
  exact (Route.cycle_bound hr l (by have := s.order; omega) dvd).1

theorem character_first_order {a b y} {X : Obj} (h : Good X)
    (s : Edge (startAt 3) a (point X)) (t : Edge (point X) b y) (fin : FinSym y)
    (d : triple.carrier →+ Additive ℂˣ) (ord : orderOf (charG d) = a)
    (e : ExtendsFixed (charG d) X.V) : 30 ≤ a :=
  toral_first_order h s t fin _ ord e
    (character_cycle d (by have := s.order; omega))

/-- Require the character itself to realize the first cyclic move. The
intermediate theory and the finite endpoint are both allowed to vary. -/
def characterOrders : Set (ℕ × ℕ) :=
  {o | Good (pack (start 3)) ∧ ∃ (X : Obj) (y : Point), Good X ∧
    Edge (point X) o.2 y ∧ FinSym y ∧
    ∃ (d : triple.carrier →+ Additive ℂˣ) (e : ExtendsFixed (charG d) X.V), Cyclic o.1 e}

/-- Componentwise minimality uses only the two construction inputs. -/
theorem least_character_orders (m : ModuleInputs) (s : ShiftSectors) :
    IsLeast characterOrders (30,2) := by
  refine ⟨⟨initial_good 3,pack leechVOA,moonPoint,leech_good,m.inversion,moon_finite,
    phase zeta,shiftEmbedding,shift_cyclic s⟩,?_⟩
  rintro ⟨a,b⟩ ⟨h,X,y,k,t,f,d,e,cy⟩
  have step : Edge (startAt 3) a (point X) :=
    ⟨_,_,h,k,rfl,rfl,charG d,e,cy⟩
  exact ⟨character_first_order k step t f d cy.2.1 e,t.order⟩

theorem first_order (coords : Coordinates) {n} (e : Edge (startAt 3) n leechPoint) :
    30 ≤ n := by
  obtain ⟨g,o,⟨j⟩⟩ := e.both.1
  have pos : 0 < orderOf g := by have := e.order; omega
  rw [← o]
  apply leech_order pos j
  rcases coords g pos j with ⟨d,eq⟩ | ⟨r,hr,axis,p,inj,dvd,moves,lines⟩
  · subst g; exact character_cycle d pos
  · exact root_cycle_toral pos (cycle_from_lines g r hr axis p inj dvd moves lines)

theorem middle_leech {a b x y}
    (s : Edge (startAt 3) a x) (t : Edge x b y) (fin : FinSym y) : x = leechPoint :=
  (before_quiet t (s.stays initial24) (quiet_of_finite t.members.2 fin)).resolve_right
    (no_quiet_neighbor s)

/-- If the second order is two, every representative of the endpoint
contains a conformal copy of the very same fixed algebra used in Moonshine. -/
theorem two_step_plus {a x} {Y : Obj} (s : Edge (startAt 3) a x)
    (t : Edge x 2 (point Y)) (fin : FinSym (point Y)) :
    Nonempty (ExtendsFixed leechTheta Y.V) := by
  have eq := middle_leech s t fin
  exact contains_plus (eq ▸ t) (quiet_iff.mp (quiet_of_finite t.members.2 fin))

theorem optimal_orders (coords : Coordinates) {a b x y}
    (s : Edge (startAt 3) a x) (t : Edge x b y) (fin : FinSym y) :
    x = leechPoint ∧ 30 ≤ a ∧ 2 ≤ b := by
  have eq := middle_leech s t fin
  exact ⟨eq,first_order coords (eq ▸ s),t.order⟩

/-- The two lower bounds need no assumptions about the existence of
the proposed path, charge-24 classification or the Monster group. -/
theorem lower_bounds {m ns y} (pos : 0 < m)
    (p : Path (startAt m) ns y) (fin : FinSym y) :
    3 ≤ m ∧ (m = 3 → 2 ≤ ns.length) :=
  ⟨copies_bound pos p fin,fun eq => minimum_length_bound (eq ▸ p) fin⟩

def counts : Set ℕ := {m | 0 < m ∧ ∃ ns y, Path (startAt m) ns y ∧ FinSym y}
def lengths : Set ℕ := {d | ∃ ns y, Path (startAt 3) ns y ∧ FinSym y ∧ ns.length = d}

/-- Attainment needs only the construction. Neither classification nor
identification of the group enters these two minimum statements. -/
theorem exact_minima (members : ModuleInputs) (shift : ShiftSectors) :
    IsLeast counts 3 ∧ IsLeast lengths 2 := by
  have p := constructed members shift
  refine ⟨⟨⟨by decide,_,_,p,moon_finite⟩,?_⟩,⟨⟨_,_,p,moon_finite,rfl⟩,?_⟩⟩
  · rintro m ⟨pos,_,_,q,f⟩
    exact copies_bound pos q f
  · rintro d ⟨_,_,q,f,rfl⟩
    exact minimum_length_bound q f

theorem endpoint_unique (id : QuietIdentifications) {ns y}
    (p : Path (startAt 3) ns y) (fin : FinSym y) : y = moonPoint :=
  quiet_endpoint id p initial24 (fun q => (not_quiet_start q).elim)
    (quiet_of_finite p.members.2 fin)

/-- The original four conclusions on the fixed graph. Membership is
required even for a length-zero path. All equalities are up to genuine
conformal VOA isomorphism. -/
def Goal (G : Type) [Group G] : Prop :=
  (Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint) ∧
  (∀ m ns y, 0 < m → Path (startAt m) ns y → FinSym y → 3 ≤ m) ∧
  (∀ ns y, Path (startAt 3) ns y → FinSym y →
    y = moonPoint ∧ HasGroup y G ∧ 2 ≤ ns.length) ∧
  (∀ a b x y, Edge (startAt 3) a x → Edge x b y → FinSym y →
    x = leechPoint ∧ 30 ≤ a ∧ 2 ≤ b)

theorem route {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (members : ModuleInputs) (shift : ShiftSectors)
    (id : QuietIdentifications) (coords : Coordinates) : Goal G := by
  refine ⟨⟨constructed members shift,moon_finite⟩,fun _ _ _ => copies_bound,?_,
    fun _ _ _ _ => optimal_orders coords⟩
  intro ns y p fin
  have eq := endpoint_unique id p fin
  exact ⟨eq,eq.symm ▸ (show HasGroup moonPoint G from group_iff.mpr iso),
    minimum_length_bound p fin⟩

#print axioms two_step_profiles
#check two_step_profiles
#print axioms abelian_unique
#check abelian_unique
#print axioms recognize_leech
#check recognize_leech
#print axioms classify_currents
#print axioms endpoint_character
#print axioms Path.record
#print axioms LeechProfile.unique
#print axioms common_passage
#check common_passage
#print axioms forced_leech
#check forced_leech
#print axioms forced_passage
#check forced_passage
#print Frame.Geometry
#print HasChargeLattice
#print LeechProfile
#print MoonProfile
#print axioms middle_structure
#check middle_structure
#print axioms middle_currents
#print axioms least_character_orders
#check least_character_orders
#print axioms character_first_order
#check endpoint_character
#check middle_currents
#check character_first_order
#print axioms lower_bounds
#print axioms copies_bound
#print axioms exact_minima
#print axioms endpoint_unique
#print axioms two_step_plus
#check two_step_plus
#print axioms middle_leech
#check middle_leech
#print axioms optimal_orders
#print axioms minimum_length_bound
#print axioms from_moon
#print axioms route
#check lower_bounds
#check copies_bound
#check exact_minima
#check endpoint_unique
#check optimal_orders
#check minimum_length_bound
#check route
#print ModuleInputs
#print ShiftSectors
#print LeechRecognition
#print QuietIdentifications
#print Coordinates
#print Goal
end MonsterRoute.Canonical
