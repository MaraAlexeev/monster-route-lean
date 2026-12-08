import VOA.Moonshine.HeisenbergTwistedModuleFieldComm

/-! Finite Taylor expansions for moving a collision past an insertion.
The argument function vanishes in high degrees in every application
of a summation rule. No analytic summability is implicit. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


def J (a s : ℂ) (f : ℕ → M) : M := ∑ᶠ i, (cbinom a i * s^i) • f i

theorem box (a s : ℂ) (f : ℕ → M) (d : ℕ) (cut : ∀ i ≥ d, f i = 0) :
    J a s f = ∑ i ∈ range d, (cbinom a i * s^i) • f i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact mem_range.mpr (lt_of_not_ge (fun h => hi (by simp [cut i h])))

theorem zero (a s : ℂ) : J a s (fun _ => (0:M)) = 0 := by simp [J]

theorem congr {f g : ℕ → M} {a s : ℂ} (h : ∀ i, f i = g i) :
    J a s f = J a s g := congrArg _ (funext h)

theorem map (a s : ℂ) (f : ℕ → M) (L : M →ₗ[ℂ] N)
    (d : ℕ) (cut : ∀ i ≥ d, f i = 0) :
    L (J a s f) = J a s (fun i => L (f i)) := by
  rw [box _ _ _ d cut,box _ _ _ d (fun i h => by rw [cut i h,map_zero])]
  simp only [map_sum,map_smul]

def Boxed (d : ℕ) (F : ℕ → ℕ → M) : Prop :=
  ∀ i j, d ≤ i ∨ d ≤ j → F i j = 0

theorem two (a s b t : ℂ) (F : ℕ → ℕ → M) {d : ℕ} (cut : Boxed d F) :
    J a s (fun i => J b t (F i)) =
      ∑ i ∈ range d, ∑ j ∈ range d, (cbinom a i * s^i * (cbinom b j * t^j)) • F i j := by
  rw [box _ _ _ d (fun i hi => by rw [show F i = fun _ => 0 from funext (fun j => cut i j (.inl hi)),zero])]
  refine sum_congr rfl fun i _ => ?_
  rw [box _ _ _ d (fun j hj => cut i j (.inr hj)),smul_sum]
  simp only [mul_smul]

theorem swap (a s b t : ℂ) {F : ℕ → ℕ → M} {d : ℕ} (cut : Boxed d F) :
    J a s (fun i => J b t (fun j => F i j)) =
      J b t (fun j => J a s (fun i => F i j)) := by
  rw [two _ _ _ _ _ cut,two _ _ _ _ _ (d := d) (fun j i h => cut i j h.symm),sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (cbinom a i * s^i)]

theorem split (a b s : ℂ) (f : ℕ → M) (d : ℕ) (cut : ∀ i ≥ d, f i = 0) :
    J (a+b) s f = J a s (fun i => J b s (fun j => f (i+j))) := by
  rw [box _ _ _ d cut,two _ _ _ _ _ (d := d) (fun i j h => cut _ (by omega)),
    sum_range_sq_eq_sum_antidiagonal d _ (by intro i j h; simp [cut _ h])]
  refine sum_congr rfl fun k _ => ?_
  rw [cbinom_add,sum_mul,sum_smul]
  refine sum_congr rfl fun p hp => ?_
  have e := mem_antidiagonal.mp hp
  rw [← e,pow_add]
  module

/-- In the factor with exponent i only powers up to i occur.
After selecting p of these, reindex the old degree as p+r. -/
theorem select (a s t : ℂ) (F : ℕ → ℕ → M) (d : ℕ)
    (cut : ∀ i ≥ d, ∀ p, F i p = 0) :
    J a s (fun i => J (i:ℂ) t (F i)) =
      J a (s*t) (fun p => J (a-p) s (fun r => F (p+r) p)) := by
  let G := fun p r : ℕ =>
    (cbinom a p * (s*t)^p * (cbinom (a-p) r * s^r)) • F (p+r) p
  have z : ∀ p r, d ≤ p+r → G p r = 0 := fun p r h => by simp [G,cut _ h]
  trans ∑ p ∈ range d, ∑ r ∈ range d, G p r
  · rw [box _ _ _ d (fun i hi => by rw [show F i = fun _ => 0 from funext (cut i hi),zero]),
      sum_range_sq_eq_sum_antidiagonal d G z]
    refine sum_congr rfl fun i _ => ?_
    have e : J (i:ℂ) t (F i) = ∑ p ∈ range (i+1), (cbinom (i:ℂ) p * t^p) • F i p := by
      apply finsum_eq_sum_of_support_subset
      intro p hp
      exact mem_range.mpr (by by_contra! h; exact hp (by simp [cbinom_natCast_of_lt (by omega : i < p)]))
    rw [e,smul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
    refine sum_congr rfl fun p hp => ?_
    have le := mem_range.mp hp
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
    simp only [G,Nat.add_sub_cancel_left,smul_smul,mul_pow,pow_add]
    rw [show cbinom a p * (s^p*t^p) * (cbinom (a-p) r * s^r) =
      cbinom a (p+r) * (s^p*s^r) * (cbinom ((p+r:ℕ):ℂ) p * t^p) by
        linear_combination -(s^p*s^r*t^p) * cbinom_mul_choose a p r]
  · symm
    rw [box _ _ _ d (fun p hp => by simp only [show ∀ r, F (p+r) p = 0 from
      fun r => cut _ (by omega) _,zero])]
    refine sum_congr rfl fun p _ => ?_
    rw [box _ _ _ d (fun r hr => cut _ (by omega) _),smul_sum]
    simp only [G,mul_smul]

#print axioms split
#print axioms select
end MonsterRoute.Fractional.Jet
end
