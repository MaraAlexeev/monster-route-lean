import Character24
import Membership
import VOA.Core.InvariantFormPStep

/-! At charge 24 the only possible dimension mismatch is at weight one.
A conformal embedding is already onto at weight two, so [L₁,L₋₁] = 2L₀
recovers the missing grade. This also applies to the concrete Moonshine
theory without assuming its module classification. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

private theorem on_grade (j : Inclusion V W) (n : ℤ)
    (d : Module.finrank ℂ (V.grading n) = Module.finrank ℂ (W.grading n)) :
    W.grading n ≤ LinearMap.range j.f := by
  have := V.finrank n
  have := W.finrank n
  let r := (j.f.comp (V.grading n).subtype).codRestrict (W.grading n)
    (fun x => j.grade n x.property)
  have inj : Function.Injective r := fun _ _ e => Subtype.ext (j.inj (congrArg Subtype.val e))
  intro x hx
  obtain ⟨a,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp inj ⟨x,hx⟩
  exact ⟨a.val,congrArg Subtype.val h⟩

theorem onto_except_one (j : Inclusion V W)
    (primary : ∀ x, x ∈ W.grading 1 → W.L 1 x = 0)
    (dims : ∀ n : ℕ, n ≠ 1 →
      Module.finrank ℂ (V.grading n) = Module.finrank ℂ (W.grading n)) :
    Function.Surjective j.f := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← W.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun n => ?_
  by_cases one : n = 1
  · subst n
    intro x hx
    have m : W.L (-1) x ∈ W.grading 2 := W.L_neg_one_raise hx
    obtain ⟨a,ha⟩ := on_grade j 2 (dims 2 (by decide)) m
    have t := LinearMap.congr_fun W.L_one_L_neg_one x
    rw [LieRing.of_associative_ring_bracket] at t
    simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
      primary x hx,map_zero,sub_zero,W.L_zero_grading _ hx,Int.cast_one,one_smul] at t
    refine ⟨(2:ℂ)⁻¹ • V.L 1 a,?_⟩
    rw [map_smul,j.hom.map_L j.conformal,ha,t,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rcases lt_or_ge n 0 with neg | pos
  · rw [W.positivity n neg]; exact bot_le
  lift n to ℕ using pos
  exact on_grade j _ (dims n (by omega))

theorem regular_dims (X : Obj) (h : Good X) (c : X.V.centralCharge = 24)
    (n : ℕ) (ne : n ≠ 1) :
    (Thermal.dims X.V n : ℂ) = PowerSeries.coeff n JShift := by
  have t := (charge24_formula X.V h.2.1 h.2.2 c).2 n
  rw [ite_eq_right ne] at t
  exact sub_eq_zero.mp t

theorem inclusion_onto {X Y : Obj} (x : Good X) (y : Good Y)
    (c : X.V.centralCharge = 24) (j : Inclusion X.V Y.V) : Function.Surjective j.f := by
  have t := y.2.1.toStronglyFinite
  apply onto_except_one j ((VertexOperatorAlgebra.selfDual_iff t.simple).mp t.selfDual)
  intro n ne
  have e := (regular_dims X x c n ne).trans (regular_dims Y y ((j.charge y.1).trans c) n ne).symm
  exact Nat.cast_injective (R := ℂ) e

theorem moon_dims (n : ℕ) :
    (Thermal.dims VnatVOA n : ℂ) = PowerSeries.coeff n JShift := by
  unfold Thermal.dims
  rw [VnatVOA_grading]
  exact finrank_gradingNat_eq_coeff_JShift n

/-- No hypothesis on Moonshine's rationality is needed to recognize it
once its conformal copy has been found in a charge-24 member. -/
theorem moon_recognition {X : Obj} (h : Good X) :
    point X = moonPoint ↔ Nonempty (Inclusion VnatVOA X.V) := by
  constructor
  · intro e
    obtain ⟨j,_⟩ := same.mp e.symm
    exact ⟨j⟩
  rintro ⟨j⟩
  have c := (j.charge h.1).trans moon_charge
  have t := h.2.1.toStronglyFinite
  apply Eq.symm
  apply same.mpr
  refine ⟨j,j.inj,onto_except_one j ((VertexOperatorAlgebra.selfDual_iff t.simple).mp t.selfDual) ?_⟩
  intro n ne
  exact Nat.cast_injective (R := ℂ) ((moon_dims n).trans (regular_dims X h c n ne).symm)

/-- The lattice theta calculation gives the full Leech character
independently of any theorem about its module category. -/
theorem leech_dims (n : ℕ) :
    (Thermal.dims leechVOA n : ℂ) - PowerSeries.coeff n JShift =
      if n = 1 then 24 else 0 := by
  have t := coeff_leechTheta_mul_fock n
  rw [leechTheta_mul_fock] at t
  change (Module.finrank ℂ (LatGen.gradingLatGen leech (n:ℤ)) : ℂ) - _ = _
  rw [← t,← JShift_add]
  simp only [map_sub,map_add,map_smul,smul_eq_mul,PowerSeries.coeff_X]
  split <;> ring

theorem matches_leech (X : Obj) (h : Good X) (c : X.V.centralCharge = 24)
    (d : Module.finrank ℂ (X.V.grading 1) = 24) (n : ℕ) :
    Thermal.dims X.V n = Thermal.dims leechVOA n := by
  have e : Thermal.dims X.V 1 = 24 := d
  have t := (charge24_formula X.V h.2.1 h.2.2 c).2 n
  rw [e,Nat.cast_ofNat] at t
  exact Nat.cast_injective (R := ℂ) (sub_left_inj.mp (t.trans (leech_dims n).symm))

theorem leech_recognition {X : Obj} (h : Good X) :
    Iso X (pack leechVOA) ↔ Nonempty (Inclusion leechVOA X.V) := by
  constructor
  · intro e
    obtain ⟨j,_⟩ := e.symm
    exact ⟨j⟩
  rintro ⟨j⟩
  have c := (j.charge h.1).trans leechVOA_centralCharge
  have t := h.2.1.toStronglyFinite
  apply Iso.symm
  refine ⟨j,j.inj,onto_except_one j ((VertexOperatorAlgebra.selfDual_iff t.simple).mp t.selfDual) ?_⟩
  intro n ne
  have e := leech_dims n
  rw [ite_eq_right ne] at e
  exact Nat.cast_injective (R := ℂ)
    ((sub_eq_zero.mp e).trans (regular_dims X h c n ne).symm)

#print axioms matches_leech
#print axioms leech_recognition
#print axioms inclusion_onto
#print axioms moon_recognition
end MonsterRoute.Canonical
