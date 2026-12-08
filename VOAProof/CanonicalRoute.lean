import Membership
import ShiftModels
import SimpleRoots
import Endpoint
import FiniteQuiet
import LowCharge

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
    ⟨_,_,m.initial,m.lattice,rfl,rfl,principalShift,shiftEmbedding,shift_cyclic s⟩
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

/-- Only successors without currents need identification in either case. -/
structure QuietIdentifications : Prop where
  leech : ∀ {n y}, Edge leechPoint n y → Quiet y → y = moonPoint
  moon : ∀ {n y}, Edge moonPoint n y → Quiet y → y = moonPoint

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

theorem before_quiet (split : Charge24) {x y n} (e : Edge x n y)
    (charge : ∀ X, point X = x → X.V.vacuum ≠ 0 → X.V.centralCharge = 24)
    (q : Quiet y) : x = leechPoint ∨ Quiet x := by
  obtain ⟨X,h,rfl⟩ := e.members.1
  obtain ⟨Y,rfl⟩ := representative y
  rcases split X h (charge X rfl h.1) with ss | l | z
  · exact (quiet_blocks_ss e.order e.both.1 q ss).elim
  · exact Or.inl (same.mpr l)
  · exact Or.inr (quiet_iff.mpr z)

theorem from_moon (split : Charge24) (id : QuietIdentifications) {n y}
    (e : Edge moonPoint n y) : y = leechPoint ∨ y = moonPoint := by
  obtain ⟨Y,h,rfl⟩ := e.members.2
  have c : Y.V.centralCharge = VnatVOA.centralCharge := e.conserve h.1
  rcases split Y h (c.trans moon_charge) with ss | l | q
  · exact (quiet_blocks_ss e.order e.both.2 quiet_moon ss).elim
  · exact Or.inl (same.mpr l)
  · exact Or.inr (id.moon e (quiet_iff.mpr q))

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

theorem quiet_endpoint (split : Charge24) (id : QuietIdentifications) {x ns y}
    (p : Path x ns y) (c : At24 x) (initial : Quiet x → x = moonPoint) :
    Quiet y → y = moonPoint := by
  induction p with
  | nil => exact initial
  | cons e _ ih =>
    apply ih (e.stays c)
    intro q
    rcases before_quiet split e c q with l | z
    · rw [l] at e
      exact id.leech e q
    · rw [initial z] at e
      exact id.moon e q

theorem first_order (coords : Coordinates) {n} (e : Edge (startAt 3) n leechPoint) :
    30 ≤ n := by
  obtain ⟨g,o,⟨j⟩⟩ := e.both.1
  have pos : 0 < orderOf g := by have := e.order; omega
  rw [← o]
  apply leech_order pos j
  rcases coords g pos j with ⟨d,eq⟩ | ⟨r,hr,axis,p,inj,dvd,moves,lines⟩
  · subst g; exact character_cycle d pos
  · exact root_cycle_toral pos (cycle_from_lines g r hr axis p inj dvd moves lines)

theorem optimal_orders (split : Charge24) (coords : Coordinates) {a b x y}
    (s : Edge (startAt 3) a x) (t : Edge x b y) (fin : FinSym y) :
    x = leechPoint ∧ 30 ≤ a ∧ 2 ≤ b := by
  have q := quiet_of_finite t.members.2 fin
  have eq := (before_quiet split t (s.stays initial24) q).resolve_right (no_quiet_neighbor s)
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

theorem endpoint_unique (split : Charge24) (id : QuietIdentifications) {ns y}
    (p : Path (startAt 3) ns y) (fin : FinSym y) : y = moonPoint :=
  quiet_endpoint split id p initial24 (fun q => (not_quiet_start q).elim)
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
    (split : Charge24) (id : QuietIdentifications) (coords : Coordinates) : Goal G := by
  refine ⟨⟨constructed members shift,moon_finite⟩,fun _ _ _ => copies_bound,?_,
    fun _ _ _ _ => optimal_orders split coords⟩
  intro ns y p fin
  have eq := endpoint_unique split id p fin
  exact ⟨eq,eq.symm ▸ (show HasGroup moonPoint G from group_iff.mpr iso),
    minimum_length_bound p fin⟩

#print axioms lower_bounds
#print axioms copies_bound
#print axioms exact_minima
#print axioms endpoint_unique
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
#print Charge24
#print QuietIdentifications
#print Coordinates
#print Goal
end MonsterRoute.Canonical
