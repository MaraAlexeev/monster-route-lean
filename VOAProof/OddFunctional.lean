import FactorialSequences

/-! A short involution specialization of Miyamoto's argument
(arXiv:1306.5031). A single opposite pair with leading vacuum term
removes the need to invert a matrix of binomial coefficients. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

structure Test (g : Aut V) (f : A →ₗ[ℂ] ℂ) : Prop where
  deriv : ∀ x, f (V.toPreVertexAlgebra.T x) = f x
  kill : ∀ b, g b = b → ∀ a i, i ≤ -2 → f (V.smul b i a) = 0

open Polynomial in
theorem Regular.shift_binomial {f : ℕ → ℂ} (h : Regular f) (b : ℤ) (j : ℕ) :
    Regular (fun n => (negOnePow j * cbz (-(n:ℤ)-b) j) * f n) := by
  obtain ⟨k,p,hp⟩ := h
  refine ⟨k,C (negOnePow j) * ((∏ i ∈ Finset.range j, (-X-C (b:ℂ)-C (i:ℂ))) *
    C ((j.factorial : ℂ)⁻¹)) * p,fun n => ?_⟩
  dsimp only
  rw [cbz_apply_nonneg _ (by omega),Int.toNat_natCast,gBinom]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_neg,eval_X,← hp,Int.cast_sub,
    Int.cast_neg,Int.cast_natCast]
  ring

namespace Test
variable {f : A →ₗ[ℂ] ℂ} (h : Test g f)
include h

theorem powers (n : ℕ) (v : A) : f ((V.toPreVertexAlgebra.T ^ n) v) = f v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',End.mul_apply,h.deriv,ih]

theorem skew (a b : A) (hb : g b = b) (j : ℕ) :
    Regular (fun n => f (V.smul a (-(n:ℤ)-1-j) b)) := by
  obtain ⟨N,van⟩ := V.toPreVertexAlgebra.smul_eventually_zero b a
  let s := Finset.range (N+1).toNat
  let c := fun l : ℕ => sgn (-(l:ℤ)) * f (V.smul b ((l:ℤ)-1) a)
  let u := fun l n : ℕ => ((n+(j+l)).factorial : ℂ)⁻¹ * c l
  suffices (fun n : ℕ => f (V.smul a (-(n:ℤ)-1-j) b)) = (fun n => ∑ l ∈ s, u l n) by
    rw [this]
    exact Regular.sum s u fun l _ => Regular.divided _ _
  funext n
  let t : ℤ := -(-(n:ℤ)-1-j)-1
  rw [V.skew_mode,map_finsum f (skew_support_finite V a b t)]
  refine (finsum_eq_sum_of_support_subset _ (s := s.image (fun l => n+(j+l))) ?_).trans ?_
  · intro k hk
    rw [Function.mem_support] at hk
    rw [map_smul,map_smul,h.powers,Y_apply_eq_smul] at hk
    have lo : n+j ≤ k := by
      by_contra bad
      exact hk (by rw [h.kill b hb a _ (by dsimp [t] at *; omega),smul_zero,smul_zero])
    have hi : k-(n+j) < (N+1).toNat := by
      by_contra bad
      exact hk (by rw [van _ (by dsimp [t] at *; omega),map_zero,smul_zero,smul_zero])
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hi,by omega⟩
  rw [Finset.sum_image (by intro i _ k _ e; dsimp at e; omega)]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [u,c]
  rw [map_smul,map_smul,h.powers,show t - ((n+(j+l):ℕ):ℤ) = -(l:ℤ) by dsimp [t]; omega,
    Y_apply_eq_smul,show -(-(l:ℤ))-1 = (l:ℤ)-1 by ring]
  rfl

theorem jacobi_at (d : ℕ) (a v b : A) (ha : g a = -a) (hv : g v = -v) (hb : g b = -b)
    (top : V.smul a (d:ℤ) b = V.vacuum) (above : ∀ i, (d:ℤ) < i → V.smul a i b = 0) :
    f v = 0 := by
  obtain ⟨N,van⟩ := V.toPreVertexAlgebra.smul_eventually_zero v b
  let s := Finset.range (N+d+2).toNat
  let u := fun j n : ℕ => (negOnePow j * cbz (-(n:ℤ)-(2*(d:ℤ)+2)) j) *
    f (V.smul a (-(n:ℤ)-1-((d+1+j:ℕ):ℤ)) (V.smul v (-(d:ℤ)-2+j) b))
  have even (x y : A) (hx : g x = -x) (hy : g y = -y) (i : ℤ) :
      g (V.smul x i y) = V.smul x i y := by
    rw [g.map_smul',hx,hy,← neg_one_smul ℂ x,← neg_one_smul ℂ y,
      PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_right,neg_one_smul,neg_one_smul,neg_neg]
  have reg := Regular.sum s u fun j _ => (h.skew a _ (even v b hv hb (-(d:ℤ)-2+j)) (d+1+j)).shift_binomial (2*(d:ℤ)+2) j
  apply Regular.alternating (3*d+3)
  convert reg using 1
  funext n
  let r := -(n:ℤ)-(2*(d:ℤ)+2)
  have t := congrArg f (V.borcherds a v b r (d:ℤ) (-(d:ℤ)-2))
  unfold BL BR at t
  rw [map_sub,map_smul,map_finsum f (V.BR_fin _ _ _ _ _ _),finsum_eq_zero_of_forall_eq_zero
    (fun i => by
      rw [map_smul]
      rcases lt_or_ge i 0 with neg|pos
      · rw [cbz_apply_neg _ neg,zero_smul]
      rw [h.kill _ (even a v ha hv _) _ _ (by omega),smul_zero]),sub_eq_zero] at t
  unfold Pvu at t
  rw [finsum_eq_single _ (0:ℤ) (fun i ne => by
    rcases lt_or_gt_of_ne ne with neg|pos
    · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
    rw [above _ (by omega),PreVertexAlgebra.smul_zero_right,smul_zero])] at t
  rw [add_zero,top,sub_zero,show r + (-(d:ℤ)-2) = -(((n+(3*d+3):ℕ):ℤ))-1 by dsimp [r]; omega,
    creation_pow,cbz_zero,show negOnePow 0 = 1 by simp [negOnePow],one_mul,one_smul,
    map_smul,h.powers] at t
  rw [show negOnePow (-(n:ℤ)-2) = negOnePow r by
    rw [negOnePow,negOnePow]
    simp only [Int.even_iff]
    split_ifs <;> first | rfl | unfold r at *; omega]
  change negOnePow r • (((n+(3*d+3)).factorial : ℂ)⁻¹ • f v) = _
  unfold Puv at t
  rw [← t,map_finsum f (V.Puv_fin _ _ _ _ _ _)]
  refine (finsum_eq_sum_of_support_subset _ (s := s.image (fun j : ℕ => (j:ℤ))) ?_).trans ?_
  · intro i hi
    rw [Function.mem_support] at hi
    by_cases neg : i < 0
    · exact (hi (by rw [cbz_apply_neg _ neg,mul_zero,zero_smul,map_zero])).elim
    have lt : i.toNat < (N+d+2).toNat := by
      by_contra bad
      exact hi (by rw [van _ (by omega),PreVertexAlgebra.smul_zero_right,smul_zero,map_zero])
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr lt,by omega⟩
  rw [Finset.sum_image (by intro i _ k _ e; dsimp at e; omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,show r+(d:ℤ)-(j:ℤ) = -(n:ℤ)-1-((d+1+j:ℕ):ℤ) by dsimp [r]; omega]
  rfl

theorem jacobi (a v b : A) (ha : g a = -a) (hv : g v = -v) (hb : g b = -b)
    (top : V.smul a 1 b = V.vacuum) (above : ∀ i, 1 < i → V.smul a i b = 0) :
    f v = 0 :=
  h.jacobi_at 1 a v b ha hv hb top above

end Test
#print axioms Test.jacobi_at
#print axioms Test.jacobi
end MonsterRoute.Parity
