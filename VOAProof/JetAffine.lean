import JetDerivative

/-! Moving a derivative through an ordered product or through its
iterate. The same two shifts occur on either side of association. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1100000

theorem Short.times {f : ℕ → ℂ} (h : Short f) (g : ℕ → ℂ) :
    Short (fun i => g i * f i) := by
  obtain ⟨d,t⟩ := h
  exact ⟨d,fun i hi => by simp only [t i hi,mul_zero]⟩

theorem affine {f : ℕ → ℂ} (a s c d : ℂ) (h : Short f) :
    J a s (fun i => (c+d*i) * f i) =
    c * J a s f + d * (a*s * J (a-1) s (fun i => f (i+1))) := by
  simp only [add_mul,mul_assoc]
  rw [plus _ _ (h.times _) ((h.times _).times _)]
  change J a s (fun i => c • f i) + J a s (fun i => d • ((i:ℂ) • f i)) = _
  rw [scale,scale,moment a s h]
  simp only [smul_eq_mul,mul_assoc]

theorem previous {f : ℕ → ℂ} (a s : ℂ) (h : Short f) :
    J a s f = J (a-1) s f + s * J (a-1) s (fun i => f (i+1)) := by
  simpa only [sub_add_cancel,smul_eq_mul] using raise (a-1) s h

/-- The outer derivative has one term from the collision and one
from the power of the outer coordinate. -/
theorem outer_deriv {f : ℕ → ℂ} (l k : ℂ) (h : Short f) :
    J l (-1) (fun i => -(k+l-i) * f i) =
      -l * J (l-1) (-1) f - k * J l (-1) f := by
  simp_rw [show ∀ i : ℕ, -(k+l-i) = -(k+l)+1*(i:ℂ) from fun _ => by ring]
  rw [affine _ _ _ _ h,previous l (-1) h]
  ring

theorem inner_deriv {f : ℕ → ℂ} (l m : ℂ) (h : Short f) :
    J l (-1) (fun i => -(m+i) * f i) =
      l * J (l-1) (-1) (fun i => f (i+1)) - m * J l (-1) f := by
  simp_rw [show ∀ i : ℕ, -(m+i) = -m+(-1)*(i:ℂ) from fun _ => by ring]
  rw [affine _ _ _ _ h]
  ring

theorem first_iterate {f : ℕ → ℂ} (l k : ℂ) (h : Short f) :
    J k 1 (fun i => -(l+i) * f i) =
      -l * J k 1 f - k * J (k-1) 1 (fun i => f (i+1)) := by
  simp_rw [show ∀ i : ℕ, -(l+i) = -l+(-1)*(i:ℂ) from fun _ => by ring]
  rw [affine _ _ _ _ h]
  ring

theorem second_iterate {f : ℕ → ℂ} (l k p : ℂ) (h : Short f) :
    J k 1 (fun i => -(p-i) * f (i+1) + (l+i) * f i) =
      l * J k 1 f - (p-k) * J k 1 (fun i => f (i+1)) := by
  rw [plus _ _ (h.tail.times _) (h.times _)]
  simp_rw [show ∀ i : ℕ, -(p-i) = -p+1*(i:ℂ) from fun _ => by ring,
    show ∀ i : ℕ, l+i = l+1*(i:ℂ) from fun _ => by ring]
  rw [affine _ _ _ _ h.tail,affine _ _ _ _ h,previous k 1 h.tail]
  ring

#print axioms outer_deriv
#print axioms inner_deriv
#print axioms first_iterate
#print axioms second_iterate
end MonsterRoute.Fractional.Jet
end
