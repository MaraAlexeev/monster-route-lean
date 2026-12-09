import PrimeSpectrumRows
import PrimeDetours

/-! Route from cyclic row spectra and independent divisor extensions.
The vacuum normalization, positivity and residues needed in the ordinary
applications are exposed on the very same table. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {X U : Obj} {L : Label n → LWModule U.V}

theorem Copy.unit_dimension {S : AddSubgroup (Label n)} (A : Copy U X L S)
    (hx : Good X) : finrank ℂ ((L 0).isMod.weight 0) = 1 := by
  obtain ⟨e,h⟩ := A.neutral
  let f : ModuleEquiv U.V (L 0).isMod (adjointModule U.V) := ⟨e,h⟩
  let g := (e.toLinearMap.comp ((L 0).isMod.weight 0).subtype).codRestrict
    ((adjointModule U.V).weight 0) (fun v => f.maps_weight v.property)
  have inj : Function.Injective g := fun _ _ t =>
    Subtype.ext (e.injective (congrArg Subtype.val t))
  have sur : Function.Surjective g := fun y =>
    ⟨⟨e.symm y.val,f.symm.maps_weight y.property⟩,Subtype.ext (e.apply_symm_apply _)⟩
  rw [(LinearEquiv.ofBijective g ⟨inj,sur⟩).finrank_eq]
  change finrank ℂ (adjWeight U.V 0) = 1
  rw [show adjWeight U.V 0 = U.V.grading 0 by simpa using adjWeight_cast U.V 0,U.V.vacuum_grade]
  exact finrank_span_singleton (fun h => hx.1 (by rw [← A.j.hom.map_vacuum,h,map_zero]))

/-- Data available to both applications, derived from the supplied rows. -/
structure Report (D : Data) (n : ℕ) [NeZero n] (U : Obj)
    (L : Label n → LWModule U.V) : Prop where
  given : D n U L
  ordinary : Ordinary U L
  positive : ∀ x w, (L x).isMod.weight w ≠ ⊥ → w.re ≤ 0 → x = 0 ∧ w = 0
  unit : finrank ℂ ((L 0).isMod.weight 0) = 1
  source : ∃ X : Obj, Good X ∧ Nonempty (Copy U X L (H n n))
  stages : ∀ d, d ∣ n → Nonempty (Stage U L d)
  finite : StronglyFinite U.V

theorem Report.strong {D : Data} (r : Report D n U L) (a : AdmissiblyRational U.V) :
    StronglyRational U.V := ⟨r.finite,a⟩

theorem Report.vertical {D : Data} (r : Report D n U L) : Nonempty (Stage U L 1) :=
  r.stages 1 (one_dvd n)

/-- The split input. As in Boxes, all auxiliary data for fusion, mirror
and modular inversion are supplied on these labels. -/
def SplitTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    ∃ L : Label n → LWModule (fixedTheory g),
      Nonempty (RowList (F:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L) ∧
      (∀ x w, (L x).isMod.weight w ≠ ⊥ → ∃ k : ℤ, w = ((x.1*x.2).val:ℂ)/n + k) ∧
      (∀ d, d ∣ n → Nonempty (Stage (pack (fixedTheory g)) L d)) ∧
      D n (pack (fixedTheory g)) L

def OverlapUniqueness (D : Data) : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V), Report D n U L →
    ∀ d e p, d ∣ n → e*p = d → p.Prime → UniqueOver U L (H n d ⊓ H n e)

variable {D : Data}

theorem boxes_of_tables (tables : SplitTables D) : Boxes (Report D) := by
  intro X g n _ hx adm
  obtain ⟨L,⟨R⟩,res,st,d⟩ := tables X g n hx adm
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  have sf := CyclicFinite.strong_copy (MonsterRoute.Reflection.original g)
    hx.2.1.toStronglyFinite (NeZero.pos n) per
  refine ⟨L,R.src,R.kernel,st,R.read_first hx adm.1 per,?_,
    ⟨d,R.ordinary adm res,R.positive_weight adm,R.src.unit_dimension hx,⟨X,hx,⟨R.src⟩⟩,st,sf⟩⟩
  intro i pi lt
  obtain ⟨s,c⟩ := R.rows i pi lt
  exact lift_of_occurrence hx (NeZero.pos n) per s _ (R.simple _) (c.live 0)

theorem through_tables {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeTables) (split : SplitTables D) (uniq : OverlapUniqueness D)
    (mirror : Reflection (Report D)) (current : Current (Report D)) : Goal G :=
  from_boxes iso (prime_spectrum prime) (boxes_of_tables split)
    (fun n _ U L r => ⟨r.ordinary,uniq n U L r⟩) mirror current

#print axioms Report.strong
#print axioms Report.vertical
#print axioms Copy.unit_dimension
#print axioms boxes_of_tables
#print axioms through_tables
end MonsterRoute.Canonical.Subdivision
