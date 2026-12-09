import MirrorSeries

/-! Read a tensor composition at a specified total pair of modes.
The integer indexing is fixed independently for every arrow. When
the output weight does not match the indices, all three readings
below vanish. No rounding or division of a residue is used. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Crossing
set_option maxHeartbeats 950000
variable {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

def sample {T : Type} (r : ℂ → T) (p : ℂ) (i : ℤ) := r (p-i-1)

def exterior (f : ℂ → P → ℂ) (r : ℂ → P) (p σ : ℂ) (i : ℤ) :=
  f (p-i-1) (r (σ-(p-i-1)))

def interior (f : ℂ → P → ℂ) (r : ℂ → P) (q σ : ℂ) (i : ℤ) :=
  f (σ-(q-i-1)) (r (q-i-1))

theorem read_paths (f : ℂ → P → ℂ) (r : ℂ → P) (g : ℂ → Q → ℂ) (s : ℂ → Q)
    (h : ℤ → (P ⊗[ℂ] Q) →ₗ[ℂ] ℂ) (p q σ : ℂ)
    (lr : Bound (sample r q)) (ls : Bound (sample s (-q)))
    (pure : ∀ i x y, h i (x ⊗ₜ[ℂ] y) =
      ∑ᶠ j, sample f p j x * sample g (-p) (i-j) y)
    (total : ∀ a b, a+b ≠ σ → f a (r b) = 0)
    (left : ∀ a b, a ∉ Set.range (fun j : ℤ => p-j-1) → f a (r b) = 0)
    (right : ∀ a b, b ∉ Set.range (fun j : ℤ => q-j-1) → f a (r b) = 0)
    (i k : ℤ) (τ : ℂ) (sum : σ+τ = -(i:ℂ)-k-4) :
    let y := h i (tensorCoeff (sample r q) (sample s (-q)) k)
    y = conv (exterior f r p σ) (exterior g s (-p) τ) i ∧
    y = conv (interior f r q σ) (interior g s (-q) τ) k := by
  by_cases z : ∃ m : ℤ, (m:ℂ) = p+q-2-σ
  · obtain ⟨m,hm⟩ := z
    have grade (a b : ℤ) (ne : a+b ≠ m) : sample f p a (sample r q b) = 0 := by
      refine total _ _ fun e => ne (Int.cast_injective (α := ℂ) ?_)
      rw [Int.cast_add,hm]
      linear_combination -e
    constructor
    · have e := outer_coeff _ _ _ _ h lr ls pure grade (i+k) i
      rw [add_sub_cancel_left] at e
      refine e.trans (finsum_congr fun j => ?_)
      unfold exterior sample
      push_cast
      rw [hm]
      have t : τ = -(i:ℂ)-k-4-σ := by linear_combination sum
      rw [t]
      ring_nf
    · have e := inner_coeff _ _ _ _ h lr ls pure grade (i+k) k
      rw [add_sub_cancel_right] at e
      refine e.trans (finsum_congr fun j => ?_)
      unfold interior sample
      push_cast
      rw [hm]
      have t : τ = -(i:ℂ)-k-4-σ := by linear_combination sum
      rw [t]
      ring_nf
  have miss (a b : ℤ) (e : (p-a-1)+(q-b-1) = σ) : False := by
    refine z ⟨a+b,?_⟩
    rw [Int.cast_add]
    linear_combination -e
  have zero : h i (tensorCoeff (sample r q) (sample s (-q)) k) = 0 := by
    rw [tensorCoeff,map_finsum _ (finite lr ls k)]
    refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
    rw [pure]
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    rw [sample,sample,total _ _ (miss a b),zero_mul]
  constructor
  · refine zero.trans (finsum_eq_zero_of_forall_eq_zero fun j => ?_).symm
    have e : σ-(p-j-1) ∉ Set.range (fun l : ℤ => q-l-1) := by
      rintro ⟨l,t⟩
      exact miss j l (by linear_combination t)
    rw [exterior,right _ _ e,zero_mul]
  · refine zero.trans (finsum_eq_zero_of_forall_eq_zero fun j => ?_).symm
    have e : σ-(q-j-1) ∉ Set.range (fun l : ℤ => p-l-1) := by
      rintro ⟨l,t⟩
      exact miss l j (by linear_combination t)
    rw [interior,left _ _ e,zero_mul]

#print axioms read_paths
end MonsterRoute.Reflection.Single.Series
end
