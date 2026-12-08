import ChannelJacobi
import ChannelOrdinary
import SkewValue

/-! Only forward association remains for ordinary intertwining
channels. Skew translation supplies the reversed overlap. -/
noncomputable section
namespace MonsterRoute.Channels
open Complex VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1400000

def Forward (p : ℂ) (s d : ℤ → ℂ) : Prop :=
  ∀ x : ℝ, 1 < x → x < 3/2 → value s x = (x:ℂ)^p * value d ((x:ℂ)-1)

private theorem reverse_eq {p T : ℂ} {t d e : ℤ → ℂ}
    (r : Reversed T d e) (c : Converges d)
    (h : Forward (T-p+2) (fun n => t (-n)) e) :
    ∀ x : ℝ, 4/5 < x → x < 1 → value t x = (x:ℂ)^p * value d ((x:ℂ)-1) := by
  intro x l u
  have a : 0 < x := by linarith
  have n : (x:ℂ) ≠ 0 := by exact_mod_cast a.ne'
  have b : 1 < x⁻¹ := by rw [← one_div,lt_div_iff₀ a];linarith
  have f : x⁻¹ < 5/4 := by rw [← one_div,div_lt_iff₀ a];linarith
  have m : (x:ℂ)⁻¹-1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr b.ne' : x⁻¹-1 ≠ 0)
  have w : 1+((x:ℂ)⁻¹-1) = (x:ℂ)⁻¹ := by ring
  have g : 2*‖(x:ℂ)⁻¹-1‖ < 1 := by
    rw [← ofReal_inv,← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    linarith
  have q : value t x = value (fun i => t (-i)) ((x:ℝ)⁻¹:ℝ) := by
    unfold value
    rw [← (Equiv.neg ℤ).tsum_eq (fun i => t i * (x:ℂ)^i)]
    simp [zpow_neg]
  rw [q,h x⁻¹ b (by linarith),ofReal_inv,
    r.turn c m (by rw [w];exact inv_ne_zero n) g,w,
    show -((x:ℂ)⁻¹-1)/(x:ℂ)⁻¹ = x-1 by field_simp;ring,← mul_assoc,
    ← cpow_add _ _ (inv_ne_zero n),show T-p+2+(-T-2) = -p by ring,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg a.le];exact Real.pi_pos.ne),cpow_neg,inv_inv]

theorem forward_matches {p T : ℂ} {s t d e : ℤ → ℂ}
    (a : Regular 1 (fun n => s (-n))) (b : Regular 1 t) (c : Regular (-1) d)
    (r : Reversed T d e) (h : Forward p s d) (k : Forward (T-p+2) (fun n => t (-n)) e) :
    Matches p s t d := by
  have ct := b.converges (by simp)
  have cd := c.converges (by simp)
  apply matches_of_regular a b c
  obtain ⟨_,l,_⟩ := b
  obtain ⟨_,m,_⟩ := c
  exact ⟨h,extend_reversed l m ct cd (reverse_eq r cd k)⟩

variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (N : ℕ)
    (u v : A) (x : M) (f : M →ₗ[ℂ] ℂ)

def Ordered (k t : ℤ) := Forward ((k:ℂ)/N) (outer Y N u v x f k t) (iterated V Y N u v x f t)

theorem match_ordered (pos : 0 < N) (deriv : Derivative V Y N) (k t : ℤ)
    (a : Regular 1 (fun n => outer Y N u v x f k t (-n)))
    (b : Regular 1 (inner Y N u v x f k t))
    (c : Regular (-1) (iterated V Y N u v x f t))
    (h : Ordered V Y N u v x f k t) (q : Ordered V Y N v u x f (t-k+2*N) t) :
    MatchAt V Y N u v x f k t := by
  apply forward_matches a b c (reversed V Y N pos deriv u v x f t) h
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  unfold Ordered at q
  rw [show ((↑(t-k+2*(N:ℤ)):ℂ)/N) = (t:ℂ)/N-(k:ℂ)/N+2 by push_cast;field_simp,
    show outer Y N v u x f (t-k+2*N) t = (fun i => inner Y N u v x f k t (-i)) by
      funext i;unfold outer inner;ring_nf] at q
  exact q

#print axioms match_ordered
end MonsterRoute.Channels
