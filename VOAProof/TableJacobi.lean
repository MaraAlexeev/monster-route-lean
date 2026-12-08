import CyclicGraph

/-! The two elementary ways to move a nonnegative mode through a
negative product. Both are just specializations of Jacobi, applied
simultaneously in two theories. -/
noncomputable section
namespace MonsterRoute.Tables
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)
local notation "m" => act V W
local notation "vac" => (V.vacuum,W.vacuum)

private theorem pair_sum (S : Space) (a : ℤ → A) (b : ℤ → B)
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (h : ∀ i, (a i,b i) ∈ S) : (∑ᶠ i, a i, ∑ᶠ i, b i) ∈ S := by
  classical
  let s := (ha.union hb).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by simp [s,Set.subset_def]; grind),
      finsum_eq_sum_of_support_subset _ (s := s) (by simp [s,Set.subset_def]; grind)]
  have t := S.sum_mem (t := s) (fun i _ => h i)
  rw [show (∑ i ∈ s, (a i,b i)) = (∑ i ∈ s, a i, ∑ i ∈ s, b i) by ext <;> simp [Prod.fst_sum,Prod.snd_sum]] at t
  exact t

variable {V W}

theorem expand (S : Space) (x y z : P) (l k : ℤ)
    (a : ∀ j : ℤ, 0 ≤ j → m x (l-j) (m y (k+j) z) ∈ S)
    (b : ∀ j : ℤ, 0 ≤ j → m y (l+k-j) (m x j z) ∈ S) :
    m (m x l y) k z ∈ S := by
  have f {D : Type} [AddCommGroup D] [Module ℂ D] (U : VertexOperatorAlgebra D) (u v w : D) :
      U.smul (U.smul u l v) k w = Puv U u v w l 0 k - negOnePow l • Pvu U u v w l 0 k := by
    have h := U.borcherds u v w l 0 k
    unfold BR at h
    rw [finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,zero_smul]),
      cbz_zero,one_smul,add_zero,zero_add,sub_zero] at h
    exact h.symm
  simp only [act,f V x.1 y.1 z.1,f W x.2 y.2 z.2]
  apply S.sub_mem (show (Puv V _ _ _ l 0 k,Puv W _ _ _ l 0 k) ∈ S from ?_)
    (S.smul_mem (negOnePow l) (show (Pvu V _ _ _ l 0 k,Pvu W _ _ _ l 0 k) ∈ S from ?_))
  · apply pair_sum S _ _ (V.Puv_fin _ _ _ _ _ _) (W.Puv_fin _ _ _ _ _ _)
    intro i
    rcases lt_or_ge i 0 with neg|pos
    · simp [cbz_apply_neg _ neg]; exact S.zero_mem
    simpa only [act,add_zero,Prod.smul_mk] using S.smul_mem (negOnePow i * cbz l i) (a i pos)
  · apply pair_sum S _ _ (V.Pvu_fin _ _ _ _ _ _) (W.Pvu_fin _ _ _ _ _ _)
    intro i
    rcases lt_or_ge i 0 with neg|pos
    · simp [cbz_apply_neg _ neg]; exact S.zero_mem
    simpa only [act,zero_add,Prod.smul_mk] using S.smul_mem (negOnePow i * cbz l i) (b i pos)

theorem commute (S : Space) (x y z : P) (k l : ℤ)
    (a : m y l (m x k z) ∈ S)
    (b : ∀ j : ℤ, 0 ≤ j → m (m x j y) (k+l-j) z ∈ S) :
    m x k (m y l z) ∈ S := by
  have f {D : Type} [AddCommGroup D] [Module ℂ D] (U : VertexOperatorAlgebra D) (u v w : D) :
      U.smul u k (U.smul v l w) - U.smul v l (U.smul u k w) = BR U u v w 0 k l := by
    have t := U.borcherds u v w 0 k l
    unfold BL Puv Pvu at t
    rw [finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]),
      finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]),
      show negOnePow 0 = 1 by simp [negOnePow],cbz_zero,mul_one,one_smul,one_smul,one_smul,
      zero_add,zero_add,sub_zero,sub_zero,add_zero,add_zero] at t
    exact t
  suffices t : m x k (m y l z) - m y l (m x k z) ∈ S by simpa using S.add_mem t a
  simp only [act,Prod.mk_sub_mk,f]
  apply pair_sum S _ _ (V.BR_fin _ _ _ _ _ _) (W.BR_fin _ _ _ _ _ _)
  intro i
  rcases lt_or_ge i 0 with neg|pos
  · simp [cbz_apply_neg _ neg]; exact S.zero_mem
  simpa only [act,zero_add,Prod.smul_mk] using S.smul_mem (cbz k i) (b i pos)

#print axioms expand
#print axioms commute
end MonsterRoute.Tables
