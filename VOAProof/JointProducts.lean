import VOA.Core.Borcherds

/-! The span of all mode products is associative, even for arbitrary
subspaces of a pair of theories. Choose the middle Jacobi index high
enough to kill the reversed term. Both surviving sums are triangular. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

def act (x : P) (n : ℤ) (y : P) : P := (V.smul x.1 n y.1,W.smul x.2 n y.2)
local notation "m" => act V W

theorem cut (x y : P) : ∃ N : ℤ, ∀ i ≥ N, m x i y = 0 := by
  obtain ⟨r,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero x.1 y.1
  obtain ⟨s,k⟩ := W.toPreVertexAlgebra.smul_eventually_zero x.2 y.2
  exact ⟨max r s,fun i hi => Prod.ext (h i (by omega)) (k i (by omega))⟩

@[simp] theorem zero_l (i) (y : P) : m 0 i y = 0 := by
  simp [act,PreVertexAlgebra.smul_zero_left]
@[simp] theorem zero_r (x : P) (i) : m x i 0 = 0 := by
  simp [act,PreVertexAlgebra.smul_zero_right]

private theorem truncJac {D : Type} [AddCommGroup D] [Module ℂ D]
    (U : VertexOperatorAlgebra D) (x y z : D) (l k n N : ℤ)
    (high : ∀ i ≥ k, U.smul x i z = 0)
    (a : ∀ i > N, U.smul y (n+i) z = 0)
    (b : ∀ i > N, U.smul x (l+i) y = 0) :
    (∑ i ∈ Finset.Icc 0 N, (negOnePow i * cbz l i) • U.smul x (l+k-i) (U.smul y (n+i) z)) =
    ∑ i ∈ Finset.Icc 0 N, cbz k i • U.smul (U.smul x (l+i) y) (k+n-i) z := by
  have t := U.jacobi x y z l k n
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc 0 N) (by
    intro i h
    rw [Function.mem_support] at h
    have p : 0 ≤ i := by
      by_contra! e
      exact h (by rw [cbz_apply_neg _ e,mul_zero,zero_smul])
    exact Finset.mem_Icc.mpr ⟨p,le_of_not_gt fun e => h (by
      rw [a i e,high _ (by omega),U.smul_zero_right,U.smul_zero_right,smul_zero,sub_self,smul_zero])⟩),
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc 0 N) (by
      intro i h
      rw [Function.mem_support] at h
      exact Finset.mem_Icc.mpr ⟨le_of_not_gt fun e => h (by rw [cbz_apply_neg _ e,zero_smul]),
        le_of_not_gt fun e => h (by rw [b i e,U.smul_zero_left,smul_zero])⟩)] at t
  refine Eq.trans (Finset.sum_congr rfl ?_) t
  intro i hi
  have := (Finset.mem_Icc.mp hi).1
  rw [high _ (by omega),U.smul_zero_right,smul_zero,sub_zero]

private theorem first (S : Space) (N : ℤ) (hn : 0 ≤ N) (f : ℤ → P)
    (rest : ∀ i > 0, f i ∈ S) :
    (∑ i ∈ Finset.Icc 0 N, f i) ∈ S ↔ f 0 ∈ S := by
  have h : (0:ℤ) ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  rw [← Finset.add_sum_erase _ _ h]
  have t := S.sum_mem (t := (Finset.Icc 0 N).erase 0) (fun i hi =>
    rest i (lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1.symm))
  exact ⟨fun p => by simpa using S.sub_mem p t,fun p => S.add_mem p t⟩

theorem triangle (S : Space) (x y z : P) (l k n : ℤ)
    (high : ∀ i ≥ k, m x i z = 0)
    (left : ∀ i > 0, m x (l+k-i) (m y (n+i) z) ∈ S)
    (right : ∀ i > 0, m (m x (l+i) y) (k+n-i) z ∈ S) :
    m x (l+k) (m y n z) ∈ S ↔ m (m x l y) (k+n) z ∈ S := by
  obtain ⟨r,h⟩ := cut V W y z
  obtain ⟨s,t⟩ := cut V W x y
  let N := max 0 (max (r-n) (s-l))
  have a (i) (e : N < i) := h (n+i) (by dsimp [N] at e; omega)
  have b (i) (e : N < i) := t (l+i) (by dsimp [N] at e; omega)
  let f := fun i => (negOnePow i * cbz l i) • m x (l+k-i) (m y (n+i) z)
  let d := fun i => cbz k i • m (m x (l+i) y) (k+n-i) z
  have p : (∑ i ∈ Finset.Icc 0 N, f i) = ∑ i ∈ Finset.Icc 0 N, d i := by
    apply Prod.ext
    · simp only [Prod.fst_sum,f,d,act,Prod.smul_fst]
      exact truncJac V _ _ _ l k n N (fun i e => congrArg Prod.fst (high i e))
        (fun i e => congrArg Prod.fst (a i e)) (fun i e => congrArg Prod.fst (b i e))
    · simp only [Prod.snd_sum,f,d,act,Prod.smul_snd]
      exact truncJac W _ _ _ l k n N (fun i e => congrArg Prod.snd (high i e))
        (fun i e => congrArg Prod.snd (a i e)) (fun i e => congrArg Prod.snd (b i e))
  have eq : f 0 ∈ S ↔ d 0 ∈ S := by
    rw [← first S N (le_max_left _ _) f (fun i e => S.smul_mem _ (left i e)),p,
      first S N (le_max_left _ _) d (fun i e => S.smul_mem _ (right i e))]
  simpa [f,d,cbz_zero,negOnePow] using eq

theorem rebracket (S : Space) (x y z : P) :
    (∀ p q, m x p (m y q z) ∈ S) ↔ (∀ p q, m (m x p y) q z ∈ S) := by
  obtain ⟨k,h⟩ := cut V W x z
  constructor
  · intro all p q
    obtain ⟨b,t⟩ := cut V W x y
    induction p using WellFounded.induction (measure fun i => (b-i).toNat).wf generalizing q with
    | h p ih =>
      by_cases e : b ≤ p
      · rw [t p e,zero_l]; exact S.zero_mem
      rw [show q = k+(q-k) by omega]
      exact (triangle V W S x y z p k (q-k) h (fun _ _ => all _ _)
        (fun i hi => ih _ (show (b-(p+i)).toNat < (b-p).toNat by omega) _ )).mp (all _ _)
  · intro all p q
    obtain ⟨b,t⟩ := cut V W y z
    induction q using WellFounded.induction (measure fun i => (b-i).toNat).wf generalizing p with
    | h q ih =>
      by_cases e : b ≤ q
      · rw [t q e,zero_r]; exact S.zero_mem
      rw [show p = (p-k)+k by omega]
      exact (triangle V W S x y z (p-k) k q h
        (fun i hi => ih _ (show (b-(q+i)).toNat < (b-q).toNat by omega) _) (fun _ _ => all _ _)).mpr (all _ _)

#print axioms rebracket
end MonsterRoute.Products
