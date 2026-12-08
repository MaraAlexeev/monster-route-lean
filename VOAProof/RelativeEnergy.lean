import ReverseIterate

/-! The highest-weight calculation also works modulo a subspace
stable under creation, provided all positive modes land in it. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

variable (F : Frame V)

def RaisesInto (S : Submodule ℂ P) : Prop :=
  ∀ u ∈ V.grading 1, ∀ k : ℤ, k < 0 → ∀ y ∈ S, op D u k y ∈ S

def LowersInto (S : Submodule ℂ P) (y : P) : Prop :=
  ∀ u ∈ V.grading 1, ∀ k : ℤ, 0 < k → op D u k y ∈ S

theorem relative_pair (pos : 0 < N) (i : Axis) {j : ℕ}
    (lo : 0 < j) (hi : j < N) (ph : (F.b i).val ∈ g.twistedEigenspace N j)
    {S : Submodule ℂ P} {y : P} (up : RaisesInto D S) (down : LowersInto D S y) :
    op D (V.smul (F.b i) (-1) (F.d i)) N y - ((j:ℂ)*(N-j)/(2*N^2)) • y ∈ S := by
  obtain ⟨a,ha⟩ := cut D y (F.b i)
  obtain ⟨b,hb⟩ := cut D y (F.d i)
  let K := Finset.Icc (0:ℤ) (max a b)
  let L (k : ℤ) := (negOnePow k * cbz (-1) k) •
    (op D (F.b i) (-1*N+(N-j)-k*N) (op D (F.d i) (j+k*N) y) -
      negOnePow (-1) • op D (F.d i) (-1*N+j-k*N) (op D (F.b i) (N-j+k*N) y))
  have sum : ∑ k ∈ K, L k ∈ S := by
    refine S.sum_mem fun k hk => ?_
    have hk' := (Finset.mem_Icc.mp hk).1
    have := mul_nonneg hk' (Int.natCast_nonneg N)
    exact S.smul_mem _ (S.sub_mem
      (up _ (F.b i).property _ (by omega) _ (down _ (F.d i).property _ (by omega)))
      (S.smul_mem _ (up _ (F.d i).property _ (by omega) _ (down _ (F.b i).property _ (by omega)))))
  have eq : ∑ k ∈ K, L k =
      op D (V.smul (F.b i) (-1) (F.d i)) N y - ((j:ℂ)*(N-j)/(2*N^2)) • y := by
    funext t
    let T := (D t).twist
    have h := T.jacobi j _ ph (F.d i) (y t) (-1) (N-j) j (by simp)
    rw [finsum_eq_sum_of_support_subset _ (s := K),finsum_eq_sum_of_support_subset _ (s := Finset.range 3)] at h
    · rw [Finset.sum_apply]
      refine h.trans ?_
      have z : V.smul (F.b i) 0 (F.d i) = 0 := congrArg Subtype.val (F.comm _ _)
      have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
      change _ = T.YM (V.smul (F.b i) (-1) (F.d i)) N (y t) - ((j:ℂ)*(N-j)/(2*N^2)) • y t
      norm_num [Finset.sum_range_succ,Finset.prod_range_succ,cbinom,Nat.factorial,z,F.pair,F.dual,T.vacuum_YM,
        show (N:ℤ)-2*N = -N by ring]
      conv_rhs => rw [sub_eq_add_neg,← neg_smul]
      congr 2
      field_simp
      ring
    · intro k h
      by_contra bad
      have le : 3 ≤ k := by simpa using bad
      have m := V.smul_mem_grading (F.b i).property (F.d i).property (-1+k)
      rw [V.positivity _ (by omega),Submodule.mem_bot] at m
      exact h (by simp [m])
    · intro k h
      by_contra bad
      apply h
      by_cases neg : k < 0
      · simp [cbz_apply_neg _ neg]
      have gt : max a b < k := by
        by_contra! e
        exact bad (Finset.mem_Icc.mpr ⟨by omega,e⟩)
      have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ N by omega) (le_of_not_gt neg)
      have u : T.YM (F.b i) (N-j+k*N) (y t) = 0 := congrFun (ha _ (by omega)) t
      have v : T.YM (F.d i) (j+k*N) (y t) = 0 := congrFun (hb _ (by omega)) t
      simp only [u,v,map_zero,smul_zero,sub_zero]
  rwa [← eq]

#print axioms relative_pair
end MonsterRoute.Fractional
