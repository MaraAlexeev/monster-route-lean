import EigenFrame

/-! The zero-point energy of a fixed-point-free twist. Both ordered products in Jacobi vanish on a lowest vector. Only the vacuum contraction survives beside the quadratic term. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (F : Frame V) {w : ℂ} {x : M} {j : ℕ}
private theorem van (i : Axis) (k : ℤ) (h : 2 ≤ k) :
    V.smul (F.b i) k (F.d i) = 0 := by
  have m := V.smul_mem_grading (F.b i).property (F.d i).property k
  rwa [V.positivity _ (by omega),Submodule.mem_bot] at m

private theorem zero_prod (i : Axis) : V.smul (F.b i) 0 (F.d i) = 0 :=
  congrArg Subtype.val (F.comm _ _)

private theorem one_prod (i : Axis) : V.smul (F.b i) 1 (F.d i) = V.vacuum := by
  rw [F.pair,F.dual,ite_eq_left rfl,one_smul]

def Highest (x : M) := ∀ u ∈ V.grading 1, ∀ k : ℤ, 0 < k → T.YM u k x = 0

theorem contraction (pos : 0 < N) (i : Axis)
    (lo : 0 < j) (hi : j < N) (ph : (F.b i).val ∈ g.twistedEigenspace N j)
    (highest : Highest T x) :
    T.YM (V.smul (F.b i) (-1) (F.d i)) N x =
      ((j:ℂ)*(N-j)/(2*N^2)) • x := by
  have h := T.jacobi j _ ph (F.d i) x (-1) (N-j) j (by simp)
  rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_sum_of_support_subset _ (s := Finset.range 3)] at h
  · have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,cbinom,Nat.factorial,zero_prod,one_prod,T.vacuum_YM,
      show (N:ℤ)-2*N = -N by ring] at h
    rw [eq_neg_of_add_eq_zero_left h.symm,← neg_smul]
    congr 1
    field_simp
    ring
  · intro k h
    have a : k < 3 := by
      by_contra! le
      exact h (by simp [van F i (-1+k) (by omega)])
    exact Finset.mem_range.mpr a
  · intro k
    by_cases e : k < 0
    · rw [cbz_apply_neg _ e,mul_zero,zero_smul]
    have := mul_nonneg (le_of_not_gt e) (Int.natCast_nonneg N)
    rw [highest _ (F.d i).property _ (by omega),
        highest _ (F.b i).property _ (by omega)]
    simp

theorem highest_energy (pos : 0 < N)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i))
    {y : M} (hy : y ∈ T.weight w) (ne : y ≠ 0) (highest : Highest T y) :
    w = (∑ i, (r i:ℂ)*(N-r i))/(4*N^2) := by
  have h := congrArg (fun u => T.YM u N y) (F.sugawara sr hol c)
  simp only [Frame.casimir,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,
    LinearMap.smul_apply,T.L0_weight _ _ hy] at h
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset Axis) = Finset.univ)
    (fun i _ => contraction T F pos i (ph i).1 (ph i).2.1 (ph i).2.2 highest)
  rw [LinearMap.sum_apply] at h
  rw [h,← Finset.sum_smul,← Finset.sum_div,smul_smul] at e
  have eq := smul_left_injective ℂ ne e
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp at eq ⊢
  linear_combination eq

theorem energy_formula (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i))
    (low : Bottom T w) (live : T.weight w ≠ ⊥) :
    w = (∑ i, (r i:ℂ)*(N-r i))/(4*N^2) := by
  obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  exact highest_energy T F pos sr hol c r ph hy ne
    (fun _ hu k hk => above T pos per hu low hy k (by omega))

#print axioms contraction
#print axioms highest_energy
#print axioms energy_formula
end MonsterRoute.Fractional
