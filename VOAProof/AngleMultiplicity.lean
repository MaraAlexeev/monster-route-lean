import AngleObstruction

/-! The traces of all powers are integers. Their finite Fourier
transform counts eigenvalues. A rational polynomial taking a rational
value at a primitive root takes it at every primitive root of that order. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

open Polynomial
open scoped Classical

theorem rational_value {d : ℕ} (pos : 0 < d) {x y : ℂ}
    (hx : IsPrimitiveRoot x d) (hy : IsPrimitiveRoot y d) (p : ℚ[X]) (c : ℕ)
    (v : aeval x p = (c:ℂ)) : aeval y p = (c:ℂ) := by
  let _ : NeZero d := ⟨pos.ne'⟩
  let _ : NeZero (d:ℚ) := ⟨by exact_mod_cast pos.ne'⟩
  let _ : NeZero (d:ℂ) := ⟨by exact_mod_cast pos.ne'⟩
  have same : minpoly ℚ x = minpoly ℚ y :=
    (hx.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat pos)).symm.trans
      (hy.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat pos))
  have h := minpoly.dvd ℚ x (p := p - c) (by simp [v])
  rw [same] at h
  obtain ⟨q,e⟩ := h
  have t := congrArg (aeval y) e
  simpa [minpoly.aeval,sub_eq_zero] using t

def multiplicity (v : Axis → ℂ) (x : ℂ) :=
  (Finset.univ.filter fun i => v i = x).card

def integralTraces (v : Axis → ℂ) := ∀ k : ℕ, ∃ z : ℤ, ∑ i, v i ^ k = (z:ℂ)

theorem trace_polynomial (pn : 0 < N) (v : Axis → ℂ) (per : ∀ i, v i ^ N = 1)
    (rat : integralTraces v) :
    ∃ p : ℚ[X], ∀ x : ℂ, x^N = 1 → aeval x⁻¹ p = ((N * multiplicity v x : ℕ) : ℂ) := by
  choose z hz using rat
  refine ⟨∑ k ∈ Finset.range N, C (z k : ℚ) * X^k,fun x hx => ?_⟩
  have nz : x ≠ 0 := fun h => by rw [h,zero_pow pn.ne'] at hx; exact zero_ne_one hx
  have t (i : Axis) : ∑ k ∈ Finset.range N, v i ^ k * x⁻¹ ^ k =
      if v i = x then (N:ℂ) else 0 := by
    simp_rw [← mul_pow]
    split
    · rename_i eq; simp [eq,nz]
    rename_i ne
    have e : v i * x⁻¹ ≠ 1 := by rwa [← div_eq_mul_inv,Ne,div_eq_one_iff_eq nz]
    rw [geom_sum_eq e,mul_pow,per,inv_pow,hx]
    simp
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,eq_ratCast,Rat.cast_intCast,← hz,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [t,Finset.sum_ite,multiplicity,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_mul]
  ring

theorem equal_orders (pn : 0 < N) (v : Axis → ℂ) (per : ∀ i, v i ^ N = 1)
    (rat : integralTraces v) {x y : ℂ} (hx : x^N = 1) (eq : orderOf x = orderOf y) :
    multiplicity v x = multiplicity v y := by
  have div := orderOf_dvd_iff_pow_eq_one.mpr hx
  have hy : y^N = 1 := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ div)
  obtain ⟨p,h⟩ := trace_polynomial pn v per rat
  have t := rational_value (Nat.pos_of_dvd_of_pos div pn) (IsPrimitiveRoot.orderOf x).inv
    (show IsPrimitiveRoot y⁻¹ (orderOf x) by rw [eq]; exact (IsPrimitiveRoot.orderOf y).inv)
    p _ (h x hx)
  rw [h y hy] at t
  exact (Nat.eq_of_mul_eq_mul_left pn (Nat.cast_injective (R := ℂ) t)).symm

theorem integral_angles {g : Aut leechVOA} (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, (F.b i).val ∈ g.twistedEigenspace N (r i)) :
    integralTraces (fun i => Fractional.root N ^ r i) := by
  intro k
  obtain ⟨z,h⟩ := trace_integral (g^k)
  refine ⟨z,?_⟩
  rw [← h,LinearMap.trace_eq_matrix_trace _ F.b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t := ph i
  rw [← phase_eq,mem] at t
  have a := pow_eigen (g := g) (x := F.b i) (a := Fractional.root N ^ r i) (Subtype.ext t) k
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change _ = F.b.repr (currentMap (g^k) (F.b i)) i
  rw [a]
  simp

#print axioms equal_orders
#print axioms integral_angles
end MonsterRoute.Canonical.Quartic
