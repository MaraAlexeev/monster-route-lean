import VOA.Core.LocalSystemBare
import VOA.Core.SuperNthProduct
import VOA.Core.ReconstructionExistence

/-! Creative covariant fields local with every field local with the
seeds form a pairwise local family. Their vacuum states span a space
stable under **all** seed modes, including the singular products. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.Reconstruction Module
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {a b : FormalDist (End ℂ A)} {T : End ℂ A} {vac : A} {S : Set (FormalDist (End ℂ A))}

theorem bracket_cov (x : DCovariant T a) (y : DCovariant T b) (k : ℕ) :
    DCovariant T (cCoeff k (bracketDist a b)) := by
  have law : commT T (bracketDist a b) = deriv2 (bracketDist a b) := by
    apply FormalDist₂.ext
    intro s t
    simp only [commT_apply, deriv2_apply, bracketDist_apply, LieRing.of_associative_ring_bracket]
    have d := x s
    have e := y t
    rw [smul_sub,smul_sub,← smul_mul_assoc,← mul_smul_comm,← mul_smul_comm,← smul_mul_assoc,← d,← e]
    noncomm_ring
  intro m
  change commT T (mulBySubPow k (bracketDist a b)) (-1) m = _
  rw [commT_mulBySubPow,law,resByParts]
  rfl

structure Family (S : Set (FormalDist (End ℂ A))) (vac : A) (T : End ℂ A) (a : FormalDist (End ℂ A)) : Prop where
  field : IsField a
  create : ∀ q : ℤ, q < 0 → a q vac = 0
  cov : DCovariant T a
  double : ∀ c, (∀ b ∈ S, Local b c) → Local a c

namespace Family
variable (pair : ∀ a ∈ S, ∀ b ∈ S, Local a b) (x : Family S vac T a) (y : Family S vac T b)

include pair x y in
theorem mutually : Local a b :=
  x.double b (fun c hc => (y.double c (fun d hd => pair d hd c hc)).symm)

include x in
theorem diff : Family S vac T (deriv a) := by
  refine ⟨x.field.deriv,?_,x.cov.deriv',fun c h => (x.double c h).derivL⟩
  intro q h
  rw [deriv_apply,LinearMap.smul_apply]
  by_cases e : q+1 = 0
  · rw [e,zero_smul]
  rw [x.create _ (by omega),smul_zero]

include pair x y in
theorem normal : Family S vac T (nprod x.field y.field) :=
  ⟨x.field.nprod y.field,fun _ h => nprod_vacuum_neg_gen x.field y.field vac x.create y.create h,
    DCovariant.nprod x.field y.field x.cov y.cov,
    fun _ h => dong_neg x.field y.field (mutually pair x y) (x.double _ h) (y.double _ h)⟩

include x y in
theorem corner (i j : ℤ) (hi : i ≤ -1) (hj : j ≤ -1) :
    applyVec vac (bracketDist a b) i j = 0 := by
  rw [applyVec_apply,bracketDist_apply,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    x.create _ (by omega),y.create _ (by omega),map_zero,map_zero,sub_zero]

include pair x y in
theorem singular (k : ℕ) : Family S vac T (cCoeff k (bracketDist a b)) := by
  refine ⟨Fld.isField_cCoeff_bracket x.field y.field k,?_,bracket_cov x.cov y.cov k,
    fun _ h => dong_nonneg (mutually pair x y) (x.double _ h) (y.double _ h) k⟩
  intro m h
  change mulBySubPow k (bracketDist a b) (-1) m vac = _
  rw [← applyVec_apply,applyVec_mulBySubPow]
  exact mulBySubPow_zero_of_quadrant (corner x y) k (-1) m (by omega) (by omega)

end Family

def space (S : Set (FormalDist (End ℂ A))) (vac : A) (T : End ℂ A) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range (fun a : {f // Family S vac T f} => a.val 0 vac))

theorem state (x : Family S vac T a) : a 0 vac ∈ space S vac T :=
  Submodule.subset_span ⟨⟨a,x⟩,rfl⟩

theorem positive (pair : ∀ a ∈ S, ∀ b ∈ S, Local a b)
    (x : Family S vac T a) (y : Family S vac T b) (k : ℕ) :
    mode a k (b 0 vac) ∈ space S vac T := by
  have m := state (Family.singular pair x y k)
  change mulBySubPow k (bracketDist a b) (-1) 0 vac ∈ _ at m
  rw [← applyVec_apply,applyVec_mulBySubPow,
    mulBySubPow_diag_of_quadrant (Family.corner x y) k (-1) (by omega),
    applyVec_apply,bracketDist_apply,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    x.create _ (by omega),map_zero,sub_zero,show -1-(k:ℤ) = -(k:ℤ)-1 by ring] at m
  exact m

theorem regular (pair : ∀ a ∈ S, ∀ b ∈ S, Local a b)
    (x : Family S vac T a) (y : Family S vac T b) (k : ℕ) :
    a k (b 0 vac) ∈ space S vac T := by
  induction k generalizing a with
  | zero =>
    have m := state (Family.normal pair x y)
    rw [nprod_vacuum_base_gen x.field y.field vac x.create y.create,Nat.cast_zero] at *
    exact m
  | succ k ih =>
    have e := ih x.diff
    rw [deriv_apply,LinearMap.smul_apply,← Int.cast_smul_eq_zsmul ℂ] at e
    rw [Nat.cast_succ]
    exact (space S vac T).smul_mem_iff (by push_cast; exact_mod_cast Nat.succ_ne_zero k) |>.mp e

theorem stable (pair : ∀ a ∈ S, ∀ b ∈ S, Local a b)
    (x : Family S vac T a) (k : ℤ) : space S vac T ≤ (space S vac T).comap (mode a k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b,y⟩,rfl⟩
  rcases lt_or_ge k 0 with h|h
  · change a (-k-1) (b 0 vac) ∈ space S vac T
    rw [show -k-1 = ((-k-1).toNat:ℤ) by omega]
    exact regular pair x y _
  rw [show k = (k.toNat:ℤ) by omega]
  exact positive pair x y _

#print axioms stable
end MonsterRoute.Seeds
