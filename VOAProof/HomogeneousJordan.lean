import Fixed
import Mathlib.Algebra.Lie.Weights.Killing

noncomputable section
namespace MonsterRoute.Periodic
open Module Module.End LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
set_option maxHeartbeats 800000

/-! Jordan decomposition respects a cyclic grading. The derivation
argument follows Mathlib's proof for Cartan elements in Weights.Killing,
using just the generalized eigenspaces of a single adjoint operator. -/

omit [IsKilling ℂ L] in
private theorem spectral_induction (x : L) (P : L → Prop) (zero : P 0)
    (add : ∀ y z, P y → P z → P (y+z))
    (step : ∀ c y, y ∈ (ad ℂ L x).maxGenEigenspace c → P y) (y : L) : P y := by
  have h : y ∈ ⨆ c, (ad ℂ L x).maxGenEigenspace c := by
    rw [iSup_maxGenEigenspace_eq_top]; trivial
  exact Submodule.iSup_induction _ (motive := P) h step zero add

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
private theorem shift (g : L ≃ₗ⁅ℂ⁆ L) {x y : L} {a c : ℂ} (nz : a ≠ 0)
    (hx : g x = a • x) (hy : y ∈ (ad ℂ L x).maxGenEigenspace c) :
    g y ∈ (ad ℂ L x).maxGenEigenspace (c/a) := by
  obtain ⟨k,e⟩ := (mem_maxGenEigenspace _ _ _).mp hy
  refine (mem_maxGenEigenspace _ _ _).mpr ⟨k,?_⟩
  have t (n : ℕ) :
      a^n • (((ad ℂ L x - (c/a) • 1)^n) (g y)) = g (((ad ℂ L x - c • 1)^n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,
        LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        Module.End.one_apply,Module.End.one_apply,ad_apply,ad_apply,map_sub g,g.map_lie,
        map_smul g,hx,← ih,smul_lie,lie_smul,smul_sub,smul_smul,smul_smul,smul_smul]
      rw [show a*a^n*(c/a) = c*a^n by field_simp]
  exact (smul_eq_zero.mp (by rw [t,e,map_zero g])).resolve_left (pow_ne_zero k nz)

omit [FiniteDimensional ℂ L] in
private theorem center_zero {x : L} (h : ∀ y : L, ⁅x,y⁆ = 0) : x = 0 := by
  have z : ad ℂ L x = 0 := LinearMap.ext h
  apply (IsKilling.killingForm_nondegenerate ℂ L).1
  intro y
  change LinearMap.trace ℂ L (ad ℂ L x * ad ℂ L y) = 0
  rw [z,zero_mul,map_zero]

theorem homogeneous_jordan (g : L ≃ₗ⁅ℂ⁆ L) {x : L} {a : ℂ}
    (nz : a ≠ 0) (hx : g x = a • x) :
    ∃ z : L, g z = a • z ∧ _root_.IsNilpotent (ad ℂ L z) ∧
      (ad ℂ L (x-z)).IsSemisimple ∧ ∀ y : L, ⁅x,y⁆ = 0 → ⁅z,y⁆ = 0 := by
  obtain ⟨N,_,S,hs,hn,ss,eq⟩ := (ad ℂ L x).exists_isNilpotent_isSemisimple
  have nil : _root_.IsNilpotent (ad ℂ L x - S) := by rwa [eq,add_sub_cancel_right]
  have act {c : ℂ} {y : L} (hy : y ∈ (ad ℂ L x).maxGenEigenspace c) : S y = c • y := by
    rw [maxGenEigenspace_eq] at hy
    exact apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hy
      (Algebra.commute_of_mem_adjoin_self hs) ss.isFinitelySemisimple nil
  have der (u v : L) : S ⁅u,v⁆ = ⁅u,S v⁆ - ⁅v,S u⁆ := by
    revert v
    induction u using spectral_induction x with
    | zero => simp
    | add y z hy hz => intro v; rw [add_lie,map_add,map_add,add_lie,lie_add,hy,hz]; abel
    | step c y hy =>
      intro v
      induction v using spectral_induction x with
      | zero => simp
      | add u v hu hv => rw [lie_add,map_add,map_add,lie_add,add_lie,hu,hv]; abel
      | step d z hz =>
        have b : ⁅y,z⁆ ∈ (ad ℂ L x).maxGenEigenspace (c+d) :=
          lie_mem_maxGenEigenspace_toEnd (R := ℂ) (x := x) hy hz
        rw [act b,act hy,act hz,lie_smul,lie_smul,← lie_skew z y,smul_neg,
          sub_neg_eq_add,add_smul,add_comm]
  let D : LieDerivation ℂ L L := ⟨S,der⟩
  obtain ⟨u,hu⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have su : ad ℂ L u = S := by rw [← LieDerivation.coe_ad_apply_eq_ad_apply,hu]
  have equiv (y : L) : g (S y) = a • S (g y) := by
    induction y using spectral_induction x with
    | zero => simp
    | add y z hy hz => rw [map_add,map_add g,map_add g,map_add,smul_add,hy,hz]
    | step c y hy =>
      rw [act hy,act (shift g nz hx hy),map_smul g,smul_smul,mul_div_cancel₀ _ nz]
  have gu : g u = a • u := by
    apply sub_eq_zero.mp
    apply center_zero
    intro y
    obtain ⟨v,rfl⟩ := g.surjective y
    change ⁅g u - a • u,g v⁆ = 0
    rw [sub_lie,← g.map_lie,smul_lie,← ad_apply (R := ℂ),← ad_apply (R := ℂ),su,equiv,sub_self]
  refine ⟨x-u,by rw [map_sub g,hx,gu,smul_sub],by rwa [map_sub,su],
    by rwa [sub_sub_cancel,su],fun y hy => ?_⟩
  have h : y ∈ (ad ℂ L x).maxGenEigenspace 0 := by
    rw [mem_maxGenEigenspace]
    exact ⟨1,by simp [hy]⟩
  rw [sub_lie,hy,← ad_apply (R := ℂ),su,act h,zero_smul,sub_self]

#print axioms homogeneous_jordan
end MonsterRoute.Periodic
