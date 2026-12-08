import SectorMap
import ExponentialGeneration

/-! The only use of twisted Jacobi in gluing is its iterate formula
on fixed states. It propagates agreement from exponentials to all
the states they generate. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open scoped TensorProduct
open VOA.Moonshine VOA.VertexOperatorAlgebra Canonical
local notation "C" => latticeVOAGen common common_even common_pos
local notation "V" => start 3

private theorem mapped_iterate {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (W : VertexOperatorAlgebra A) (f : A →ₗ[ℂ] B)
    (u v x : A) (l n : ℤ) :
    f (W.smul (W.smul u l v) n x) =
      ∑ᶠ k : ℤ, (negOnePow k * cbz l k) •
        (f (W.smul u (l-k) (W.smul v (n+k) x)) -
         negOnePow l • f (W.smul v (l+n-k) (W.smul u k x))) := by
  rw [← BR_zero,← borcherds_base,BL_as_finsum]
  simp only [add_zero,zero_add]
  rw [map_finsum]
  · exact finsum_congr fun k => by rw [map_smul,map_sub,map_smul]
  obtain ⟨a,ha⟩ := W.toPreVertexAlgebra.smul_eventually_zero u x
  obtain ⟨b,hb⟩ := W.toPreVertexAlgebra.smul_eventually_zero v x
  apply Set.Finite.subset (Set.finite_Icc (0:ℤ) (max a (b-n)))
  intro k hk
  rw [Function.mem_support] at hk
  rw [Set.mem_Icc]
  refine ⟨not_lt.mp fun h => hk ?_,not_lt.mp fun h => hk ?_⟩
  · rw [cbz_apply_neg _ h,mul_zero,zero_smul]
  · rw [ha k (by omega),hb (n+k) (by omega),W.smul_zero_right,W.smul_zero_right,
      smul_zero,sub_self,smul_zero]

private theorem fixed_eigen (i : ℕ) (u : Shared) :
    left.f u ∈ (principalShift^i).twistedEigenspace 30 0 := by
  apply End.mem_eigenspace_iff.mpr
  change (principalShift^i) (left.f u) = Complex.exp _ • left.f u
  rw [Nat.cast_zero,mul_zero,neg_zero,zero_div,Complex.exp_zero,one_smul]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    change principalShift ((principalShift^i) (left.f u)) = _
    rw [ih,left_fixed]

private theorem cz (k : ℕ) (ne : k ≠ 0) : cbinom 0 k = 0 := by
  rw [cbinom,Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero ne)) (by simp),zero_div]

theorem matches_product {i : ℕ}
    (jac : TwistedJacobi (principalShift ^ i) 30 (Li.fields (30-i)))
    {u v : Shared} (hu : Matches i u) (hv : Matches i v) (l : ℤ) :
    Matches i ((C).smul u l v) := by
  intro n x
  have e : embed ((C).smul u l v) = leechVOA.smul (embed u) l (embed v) := by
    simp only [embed,LinearMap.comp_apply,right.hom.map_smul]
    exact intoLeech.hom.map_smul _ _ _
  have t := jac 0 _ (fixed_eigen i u) (left.f v) (transfer i x) l 0 (30*n) (by simp)
  simp only [Int.cast_zero,zero_div,zero_add,add_zero] at t
  rw [finsum_eq_single _ (0:ℕ) (fun k ne => by rw [cz k ne,zero_smul]),
    cbinom_zero,one_smul,Nat.cast_zero,add_zero,zero_mul,sub_zero] at t
  rw [e,mapped_iterate,left.hom.map_smul]
  refine Eq.trans ?_ t
  unfold Matches at hu hv
  apply finsum_congr
  intro k
  rw [hu,hv,hv,hu]
  push_cast
  ring_nf

def matching (i : ℕ) : Submodule ℂ Shared where
  carrier := {u | Matches i u}
  zero_mem' := by
    intro n x
    simp [PreVertexAlgebra.smul_zero_left]
  add_mem' := by
    intro a b ha hb n x
    simp only [map_add,PreVertexAlgebra.smul_add_left,Pi.add_apply,LinearMap.add_apply]
    exact congrArg₂ (· + ·) (ha n x) (hb n x)
  smul_mem' := by
    intro c a ha n x
    simp only [map_smul,PreVertexAlgebra.smul_smul_left,Pi.smul_apply,LinearMap.smul_apply]
    exact congrArg (c • ·) (ha n x)

theorem all_matches {i : ℕ}
    (jac : TwistedJacobi (principalShift ^ i) 30 (Li.fields (30-i)))
    (exp : ∀ a, Matches i (latChargeGen common a)) : ∀ u, Matches i u := by
  have top := exponential_generation common common_even common_pos (matching i) exp
    (fun _ h _ k => matches_product jac h k)
  intro u
  change u ∈ matching i
  rw [top]
  trivial

#print axioms all_matches
end MonsterRoute.Neighbour
