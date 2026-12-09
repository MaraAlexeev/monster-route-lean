import Direct20
import Direct18
import GenusBatch10
import ExactGroupCheck

/-! Separate recognition of a theory from identification of its group.
Only the last theorem below refers to the rational Monster model. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster
namespace Subdivision
open Fractional VOA.Classification.COne SourcePhases
open scoped Classical
set_option synthInstance.maxSize 22000
set_option backward.isDefEq.respectTransparency false

/-- A single set of tables supplies the subdivision and both prime tests.
No group comparison enters any of the three. -/
private theorem tests (prime : CanonicalCovers) (samples : SamplesExist)
    (tables : CoherentTables LocalData) (uniq : OverlapUniqueness (Shared LocalData))
    (mirror : Reflection (Report (Shared LocalData)))
    (current : Current (Report (Shared LocalData))) :
    Refines24 ∧ LeechPrime ∧ QuietPrime := by
  have st := witness_tables samples tables.witnesses uniq
  have pt := prime_of_cover_needed (canonical_covers prime) st
  exact ⟨refines_needed pt st,
    leech_prime_needed pt st (fun n _ U L h d => mirror n U L h d.1),
    quiet_from_current_needed st mirror current fixed_cofinite⟩

private theorem by_rows (rows : RowsNeeded) (samples : GeneratorSamples)
    (comparisons : ComparisonInputs) (huang : FusionInputs) :
    Refines24 ∧ LeechPrime ∧ QuietPrime := by
  refine tests ?_ samples ?_ ?_ ?_ ?_
  · intro X g n _ hx hp ord pos
    obtain ⟨_,L,t,A,_⟩ := ordinary_table hx ord
      (rows X g n hx hp.one_lt ord (Or.inl ⟨hp,pos⟩)) huang
    exact ⟨L,t,A.cover hx hp.one_lt ord⟩
  · intro X g n _ hx adm need
    obtain ⟨rat,L,t,A,support⟩ := ordinary_table hx adm.2.1
      (rows X g n hx adm.1 adm.2.1 (Or.inr ⟨adm,need⟩)) huang
    refine ⟨L,t,A,fun z _ => support z,?_⟩
    intro z ready
    subst t
    exact ⟨rat,comparisons X g n hx adm need rat L A ready⟩
  · intro n _ U L r d e p _ _ _
    exact report_unique r r.given.extra.1 (huang U (Label n)).huang _
  · intro n _ U L _ r quiet w
    obtain ⟨j,h⟩ := w
    obtain ⟨k,eq⟩ := r.ordinary.residue (1,j) _ h
    simp only [one_mul] at eq
    have same := ground_label j k eq
    subst j
    exact single_mirror (report_grid r r.given.extra.1 (huang U (Label n)).huang)
      (r.given.extra.2 quiet h) quiet h
  · apply report_current
    intro p _ _ U L r
    exact ⟨r.given.extra.1,(huang U (Label p)).huang⟩

/-- Recognition requires no choice of an endpoint group. -/
theorem prime_tests : Refines24 ∧ LeechPrime ∧ QuietPrime := by
  have reg : RegularInputs := fun _ g hx finite => CyclicFinite.cyclic_regular g finite hx.2.1
  have huang : FusionInputs := fun U J _ _ _ =>
    Fusion.rows_of_eigen VOA.Huang.GenusOneG1f.fusionEigenInput_holds U.V J
  obtain ⟨ordinary,native⟩ := ordinary_and_native
  have comparisons := comparisons_of_series (series_of_native native) huang
  have actions : ActionInputs := by
    intro X g n _ hx adm sr
    exact (OppositeTensor.Ordinary.from_ordinary hx adm.2.1 (ordinary (pack (fixedTheory g)) sr)).2
  have products : ProductInputs := by
    intro X g n _ hx _ ord _ nice
    exact (OppositeTensor.Ordinary.from_ordinary hx ord (ordinary (pack (fixedTheory g)) nice.1)).1
  have strong (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n] (hx : Good X)
      (ord : orderOf g = n) : StronglyRational (fixedTheory g) :=
    reg.strong hx (orderOf_pos_iff.mp (by rw [ord]; exact NeZero.pos n))
  refine by_rows ?_ ?_ comparisons huang
  · intro X g n _ hx big ord branch
    have sr := strong X g n hx ord
    have pos : Nice (fixedTheory g) := by
      rcases branch with h | ⟨adm,_⟩
      · exact ⟨sr,h.2.pseudo⟩
      exact SourcePhases.nice (actions X g n hx adm sr) sr adm.2.2.1
    have ch := products X g n hx big ord (branch.imp_right And.left) pos
    exact (source_actual hx ord pos ch).ordinary
  intro X g n _ hx adm
  have sr := strong X g n hx adm.2.1
  have a := actions X g n hx adm sr
  have pos := SourcePhases.nice a sr adm.2.2.1
  exact generator_sample hx adm.2.1 adm.1 pos (huang (pack (fixedTheory g)))
    (products X g n hx adm.1 adm.2.1 (Or.inr adm) pos) a

end Subdivision

/-- From any nonquiet starting point of charge 24, a quiet stop is Moonshine.
The same is true starting at Moonshine itself. -/
theorem recognize_stop {x y ns} (c : At24 x) (start : Quiet x → x = moonPoint)
    (p : Path x ns y) (q : Quiet y) : y = moonPoint := by
  obtain ⟨r,l,m⟩ := Subdivision.prime_tests
  obtain ⟨_,_,pr,s,_⟩ := Subdivision.path r c p
  exact Subdivision.along_primes l m s pr c start q

theorem quiet_stop_iff {ns y} (p : Path (startAt 3) ns y) :
    Quiet y ↔ FinSym y :=
  ⟨fun q => (recognize_stop initial24 (fun t => (not_quiet_start t).elim) p q).symm ▸ moon_finite,
    quiet_of_finite p.members.2⟩

private theorem prefix_to {x w y} (p : Walk x w y) {z} (hz : z ∈ w) :
    ∃ ns, Path x ns z.1 := by
  induction p with
  | nil => simp at hz
  | cons e _ ih =>
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨[], .nil e.members.1⟩
    obtain ⟨ns,s⟩ := ih h
    exact ⟨_, .cons e s⟩

/-- This concerns the vertices of the given walk. After its last departure
from Leech, even the intermediate vertices are Moonshine. -/
theorem final_passage {w y} (p : Walk (startAt 3) w y) (fin : FinSym y) :
    y = moonPoint ∧ ∃ pre n post, w = pre ++ (leechPoint,n) :: post ∧
      ∀ z ∈ post, z.1 = moonPoint := by
  have endPath : ∀ {x v t}, Walk x v t → ∃ ns, Path x ns t := by
    intro x v t walk
    induction walk with
    | nil h => exact ⟨[], .nil h⟩
    | cons e _ ih =>
      obtain ⟨_,s⟩ := ih
      exact ⟨_, .cons e s⟩
  obtain ⟨_,s⟩ := endPath p
  obtain ⟨pre,n,post,eq,tail⟩ := forced_leech p fin
  have start : Quiet (startAt 3) → startAt 3 = moonPoint :=
    fun t => (not_quiet_start t).elim
  refine ⟨recognize_stop initial24 start s ((quiet_stop_iff s).mpr fin),
    pre,n,post,eq,?_⟩
  intro z hz
  obtain ⟨_,t⟩ := prefix_to p (z := z) (by rw [eq]; simp [hz])
  obtain ⟨X,_,same,q,_⟩ := tail z hz
  exact recognize_stop initial24 start t ⟨X,same,q⟩

/-- The minimum proof and the independent group comparison now enter once. -/
theorem route_by_passage : Goal MonsterGriess.AutO := by
  refine ⟨⟨sharp_route.1,moon_finite⟩,fun _ _ _ => copies_bound,?_,
    fun _ _ _ _ => optimal_pair⟩
  intro ns y p fin
  have eq := recognize_stop initial24 (fun q => (not_quiet_start q).elim)
    p (quiet_of_finite p.members.2 fin)
  subst y
  exact ⟨rfl,group_iff.mpr AxisClass.exact_group,minimum_length_bound p fin⟩

#check recognize_stop
#check quiet_stop_iff
#check final_passage
#check route_by_passage
#print axioms recognize_stop
#print axioms quiet_stop_iff
#print axioms final_passage
#print axioms route_by_passage
end MonsterRoute.Canonical
