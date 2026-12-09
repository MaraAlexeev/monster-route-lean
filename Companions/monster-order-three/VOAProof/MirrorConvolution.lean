import MirrorCrossing

/-! Cancellation of complementary branch factors. Each input
has an upper-bounded exterior expansion, a lower-bounded interior
expansion and a lower-bounded iterate. After integer indexing,
the two real overlap comparisons may have different scalar factors.
If these cancel between the two inputs the Cauchy products give
exactly the untwisted analytic hypothesis used in MirrorCrossing. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Crossing
open Channels
set_option maxHeartbeats 800000

def conv (s r : ℤ → ℂ) (m : ℤ) := ∑ᶠ i, s i * r (m-i)

def Lower (s : ℤ → ℂ) : Prop := ∃ k, ∀ i, i < k → s i = 0
def Upper (s : ℤ → ℂ) : Prop := ∃ k, ∀ i, k < i → s i = 0

private def pairIndex : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun x := (x.2,x.1-x.2)
  invFun y := (y.2+y.1,y.1)
  left_inv x := by simp
  right_inv y := by simp

theorem product {s r : ℤ → ℂ} {z a b : ℂ} (nz : z ≠ 0)
    (cut : (Lower s ∧ Lower r) ∨ (Upper s ∧ Upper r))
    (u : HasSum (fun i => s i * z^i) a) (v : HasSum (fun i => r i * z^i) b) :
    HasSum (fun i => conv s r i * z^i) (a*b) := by
  have h := u.mul v (u.summable.norm.mul_norm v.summable.norm).of_norm
  apply (pairIndex.hasSum_iff.mpr h).prod_fiberwise
  intro m
  have fin : Function.HasFiniteSupport (fun i => s i * r (m-i)) := by
    rcases cut with ⟨⟨p,hp⟩,⟨q,hq⟩⟩|⟨⟨p,hp⟩,⟨q,hq⟩⟩
    · apply (Set.finite_Icc p (m-q)).subset
      intro i hi
      by_contra no
      rcases lt_or_ge i p with e|e
      · exact hi (by dsimp only;rw [hp _ e,zero_mul])
      exact hi (by dsimp only;rw [hq _ (by simp only [Set.mem_Icc] at no;omega),mul_zero])
    · apply (Set.finite_Icc (m-q) p).subset
      intro i hi
      by_contra no
      rcases lt_or_ge p i with e|e
      · exact hi (by dsimp only;rw [hp _ e,zero_mul])
      exact hi (by dsimp only;rw [hq _ (by simp only [Set.mem_Icc] at no;omega),mul_zero])
  unfold conv
  rw [← tsum_eq_finsum (L:=SummationFilter.unconditional ℤ) fin]
  refine ((summable_of_hasFiniteSupport fin).hasSum.mul_right (z^m)).congr_fun (fun i => ?_)
  change s i * z^i * (r (m-i) * z^(m-i)) = s i * r (m-i) * z^m
  rw [zpow_sub₀ nz]
  field_simp

theorem conv_value {s r : ℤ → ℂ} (l : Lower s) (k : Lower r)
    (u : Converges s) (v : Converges r) {z : ℂ} (nz : z ≠ 0) (small : ‖z‖ < 1) :
    value (conv s r) z = value s z * value r z :=
  (product nz (Or.inl ⟨l,k⟩) (u z nz small).hasSum (v z nz small).hasSum).tsum_eq

structure Branch (a b : ℝ → ℂ) (s t d : ℤ → ℂ) : Prop where
  upper : Upper s
  lower : Lower t
  iterate : Lower d
  inner : Converges t
  collision : Converges d
  continueTo : ∃ F : ℂ → ℂ,
    (∀ z ∈ slit, DifferentiableAt ℂ F z) ∧
    (∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n => s n * z^n) (F z)) ∧
    (∀ x : ℝ, 1 < x → x < 3/2 → F x = a x * value d ((x:ℂ)-1)) ∧
    (∀ x : ℝ, 1/2 < x → x < 1 → value t x = b x * value d ((x:ℂ)-1))

theorem multiply {a b c e : ℝ → ℂ} {s t d p q r : ℤ → ℂ}
    (u : Branch a b s t d) (v : Branch c e p q r)
    (outer : ∀ x : ℝ, 1 < x → x < 3/2 → a x * c x = 1)
    (inner : ∀ x : ℝ, 1/2 < x → x < 1 → b x * e x = 1) :
    Matches 0 (conv s p) (conv t q) (conv d r) := by
  obtain ⟨F,hf,of',af,bf⟩ := u.continueTo
  obtain ⟨G,hg,og,ag,bg⟩ := v.continueTo
  refine ⟨fun z n h => (product n (Or.inl ⟨u.lower,v.lower⟩)
    (u.inner z n h).hasSum (v.inner z n h).hasSum).summable,
    fun z n h => (product n (Or.inl ⟨u.iterate,v.iterate⟩)
      (u.collision z n h).hasSum (v.collision z n h).hasSum).summable,
    fun z => F z * G z,fun z h => (hf z h).mul (hg z h),
    fun z h => product (norm_pos_iff.mp (by linarith : 0 < ‖z‖)) (Or.inr ⟨u.upper,v.upper⟩)
      (of' z h) (og z h),?_,?_⟩
  · intro x l h
    have n : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast l.ne')
    have m : ‖(x:ℂ)-1‖ < 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    dsimp only
    rw [af x l h,ag x l h,Complex.cpow_zero,conv_value u.iterate v.iterate u.collision v.collision n m,
      mul_mul_mul_comm,outer x l h]
  · intro x l h
    have z : 0 < x := by linarith
    have n : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne)
    have m : ‖(x:ℂ)-1‖ < 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have nz : (x:ℂ) ≠ 0 := by exact_mod_cast z.ne'
    have sm : ‖(x:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos z]
    rw [conv_value u.lower v.lower u.inner v.inner nz sm,bf x l h,bg x l h,Complex.cpow_zero,
      conv_value u.iterate v.iterate u.collision v.collision n m,mul_mul_mul_comm,inner x l h]

#print axioms multiply
end MonsterRoute.Reflection.Single.Crossing
end
