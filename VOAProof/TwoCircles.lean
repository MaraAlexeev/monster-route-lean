import CurrentReflection

/-! The two positive rank-one lattices have norms 2n and 2nm,
where m = 4n-1. Their discriminant labels are the two charges
modulo those norms. The other labels are x and y-x modulo n. -/
namespace MonsterRoute.Reflection

/-- Before reduction modulo one the total quadratic value is a square. -/
theorem isotropic (n : ℚ) (pos : 1 < n) (x y : ℚ) :
    (2*x-y)^2/(4*n) + ((4*n-1)*y)^2/(4*n*(4*n-1)) + x*(y-x)/n = y^2 := by
  have h : 0 < 4*n-1 := by linarith
  have p : 0 < n := by linarith
  field_simp
  ring

/-- Using actual momenta in place of residue representatives changes
the total weight by an integer. -/
theorem shifted_value (n : ℚ) (pos : 1 < n) (x y l k : ℚ) :
    (2*x-y+2*n*l)^2/(4*n) + ((4*n-1)*y+2*n*(4*n-1)*k)^2/(4*n*(4*n-1)) +
      x*(y-x)/n =
    y^2 + l*(2*x-y) + n*l^2 + (4*n-1)*k*y + n*(4*n-1)*k^2 := by
  have h : 0 < 4*n-1 := by linarith
  have p : 0 < n := by linarith
  field_simp
  ring

/-- The requested pair of exact charges selects one orbifold summand.
Use (i,j) = (0,0), (0,1), (1,0) for the neutral, ordinary and twisted
spaces respectively. The argument also covers even n. -/
theorem selects (n x y l k i j : ℤ) (pos : 1 < n)
    (first : 2*x-y+2*n*l = i-j)
    (second : (4*n-1)*y+2*n*(4*n-1)*k = (4*n-1)*(i+j)) :
    n ∣ x-i ∧ n ∣ (y-x)-j := by
  have m : 4*n-1 ≠ 0 := by omega
  have t : y+2*n*k = i+j := mul_left_cancel₀ m (by linear_combination second)
  have e : 2*(x-i) = 2*(n*(-k-l)) := by linear_combination first + t
  have f : 2*((y-x)-j) = 2*(n*(l-k)) := by linear_combination t - first
  exact ⟨⟨-k-l,by omega⟩,⟨l-k,by omega⟩⟩

theorem current_weight (n : ℚ) (pos : 1 < n) :
    2^2/(4*n) + (1-1/n) = 1 := by
  have p : 0 < n := by linarith
  field_simp
  ring

#print axioms isotropic
#print axioms shifted_value
#print axioms selects
#print axioms current_weight
end MonsterRoute.Reflection
