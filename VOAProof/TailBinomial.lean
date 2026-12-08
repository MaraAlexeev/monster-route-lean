import ExponentialTail

/-! Multiplying a sequence by a polynomial of degree d costs at
most d extra initial zero coefficients after exponential convolution. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA
set_option maxHeartbeats 1200000

theorem plus (a : ℂ) (f g : ℕ → ℂ) :
    E a (fun i => f i + g i) = E a f + E a g := map_add _ f g

theorem vanish_prod (a : ℂ) (p : ℤ) (d : ℕ) (f : ℕ → ℂ) (h : Ends f)
    (z : ∀ j ≤ d, E a (fun i => f (i+j)) = 0) :
    E a (fun i => (∏ k ∈ Finset.range d, ((p:ℂ) + i - k)) * f i) = 0 := by
  induction d generalizing p f with
  | zero => simpa using z 0 le_rfl
  | succ d ih =>
    let g := fun i : ℕ => (∏ k ∈ Finset.range d, ((p:ℂ) + i - k)) * f i
    have eg : Ends g := by
      obtain ⟨N,t⟩ := h
      exact ⟨N,fun i l => by simp [g,t i l]⟩
    have v : E a g = 0 := ih p f h (fun j l => z j (by omega))
    have w : E a (fun i => g (i+1)) = 0 := by
      have t := ih (p+1) (fun i => f (i+1))
        (by obtain ⟨N,t⟩ := h; exact ⟨N,fun i l => t _ (by omega)⟩)
        (fun j l => by simpa only [Nat.add_assoc] using z (j+1) (by omega))
      convert t using 2
      simp only [g,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one]
      funext i
      congr 1
      exact Finset.prod_congr rfl fun _ _ => by ring
    have eq (i : ℕ) :
        (∏ k ∈ Finset.range (d+1), ((p:ℂ) + i - k)) * f i =
          ((p:ℂ)-d)*g i + i*g i := by
      rw [Finset.prod_range_succ]
      unfold g
      ring
    simp_rw [eq]
    rw [plus a (fun i => ((p:ℂ)-d)*g i) (fun i => i*g i),scale,index _ _ eg,v,w]
    simp

theorem vanish_binomial (a : ℂ) (p : ℤ) (d : ℕ) (f : ℕ → ℂ) (h : Ends f)
    (z : ∀ j ≤ d, E a (fun i => f (i+j)) = 0) :
    E a (fun i => cbz (p+i) d * f i) = 0 := by
  have eq (i : ℕ) : cbz (p+i) d * f i =
      ((d.factorial:ℂ)⁻¹) * ((∏ k ∈ Finset.range d, ((p:ℂ) + i - k)) * f i) := by
    rw [cbz_apply_nonneg _ (by omega),Int.toNat_natCast,gBinom]
    push_cast
    ring
  simp_rw [eq]
  rw [scale,vanish_prod a p d f h z,mul_zero]

#print axioms vanish_binomial
end MonsterRoute.CyclicFinite
