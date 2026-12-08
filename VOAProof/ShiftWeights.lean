import Orbifolds
import Reverse

/-! Weight and sector arithmetic for the principal shift. These statements
concern every momentum in each full shifted coset, before the integral
extension is selected. They do not assume a twisted Jacobi identity. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.CartanLattices VOA.LatGen VOA.Moonshine

/-- Thirty times the conformal weight of momentum x + iR/30 with
oscillator degree d. Division is exact because the original lattice is even. -/
def ticks (i : ℕ) (x : triple.carrier) (d : ℕ) : ℤ :=
  30 * (F x x / 2 + d) + i * (F diagonal x + 31 * i)

theorem ticks_exact (i : ℕ) (x : triple.carrier) (d : ℕ) :
    60 * ticks i x d = F (num x i) (num x i) + 1800*d := by
  have ev : 2 ∣ F x x := copies_even e8_even 3 x
  have h : 2 * (F x x / 2) = F x x := by omega
  simp only [ticks,num,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    fsym x diagonal,show F diagonal diagonal = 1860 from diagonal_norm]
  generalize F x x / 2 = k at h ⊢
  rw [← h]
  ring

theorem ticks_pos {i : ℕ} (hi : 0 < i) (lt : i < 30)
    (x : triple.carrier) (d : ℕ) : 0 < ticks i x d := by
  have ne : num x i ≠ 0 := by
    intro z
    have t : F (num x i) testRoot = 0 := by rw [z,map_zero,LinearMap.zero_apply]
    simp only [num,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show F diagonal testRoot = 1 from test_pair] at t
    omega
  have p : 0 < F (num x i) (num x i) := copies_pos e8_posDef 3 _ ne
  have := ticks_exact i x d
  omega

theorem selected_integral {i : ℕ} {x : triple.carrier} (g : glue x i) (d : ℕ) :
    30 ∣ ticks i x d := dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right g _)

theorem generator_integral (x : triple.carrier) (d : ℕ) :
    30 ∣ ticks 1 x d ↔ glue x 1 := by
  unfold ticks glue
  push_cast
  omega

theorem coprime_integral {i : ℕ} (cop : Nat.Coprime i 30)
    (x : triple.carrier) (d : ℕ) : 30 ∣ ticks i x d ↔ glue x i := by
  refine ⟨fun h => ?_,fun g => selected_integral g d⟩
  have c : IsCoprime (30:ℤ) (i:ℤ) := by exact_mod_cast cop.symm.isCoprime
  apply c.dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_right (30:ℤ) (F x x / 2 + d))).mp h

/-- A composite-order pitfall. Taking all integral weights in every
sector would include this degree-10 momentum, excluded by the gluing. -/
theorem integral_is_too_large :
    ∃ x : triple.carrier, 30 ∣ ticks 10 x 0 ∧ ¬ glue x 10 := by
  refine ⟨(2:ℤ) • testRoot,?_⟩
  unfold ticks glue
  rw [map_smul (F diagonal),smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
  omega

def latticeWeight (i : ℕ) (w : ℂ) : Prop :=
  ∃ x d, w = (ticks i x d : ℂ) / 30

theorem positive_spectrum {i : ℕ} (hi : 0 < i) (lt : i < 30) :
    ∃ a : ℕ, 0 < a ∧ latticeWeight i ((a:ℂ)/30) ∧
      ∀ w, latticeWeight i w → ∃ d : ℕ, w = (a:ℂ)/30 + (d:ℂ)/30 := by
  classical
  have ex : ∃ a : ℕ, ∃ x d, ticks i x d = (a:ℤ) :=
    ⟨(ticks i 0 0).toNat,0,0,by have := ticks_pos hi lt 0 0; omega⟩
  obtain ⟨x,d,h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,by have := ticks_pos hi lt x d; omega,⟨x,d,by rw [h,Int.cast_natCast]⟩,?_⟩
  rintro _ ⟨y,b,rfl⟩
  have p := ticks_pos hi lt y b
  have le := Nat.find_min' ex (m := (ticks i y b).toNat) ⟨y,b,by omega⟩
  refine ⟨(ticks i y b).toNat - Nat.find ex,?_⟩
  have eq : ticks i y b = (Nat.find ex : ℤ) + (((ticks i y b).toNat - Nat.find ex : ℕ) : ℤ) := by omega
  have t := congrArg (fun z : ℤ => (z : ℂ)) eq
  simp only [Int.cast_add,Int.cast_natCast] at t
  exact (congrArg (· / (30:ℂ)) t).trans (add_div _ _ _)

theorem zeta_primitive : IsPrimitiveRoot (zeta : ℂ) 30 :=
  Complex.isPrimitiveRoot_exp 30 (by decide)

/-- Every one of the thirty specified eigenvalues actually occurs on
the target. Transport the pure charge state across the lattice isometry. -/
theorem dual_eigen (i : ℕ) :
    ∃ x, leechDual x = (zeta : ℂ)^i • x ∧ x ≠ 0 := by
  obtain ⟨a,ha⟩ := all_sectors (i : ZMod 30)
  have dvd : (30:ℤ) ∣ F a.val testRoot - (i:ℤ) := by
    have e : ((F a.val testRoot - (i:ℤ) : ℤ) : ZMod 30) = 0 := by
      rw [Int.cast_sub,Int.cast_natCast]
      exact sub_eq_zero.mpr ha
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have per : orderOf zeta = 30 := (orderOf_injective torus torus_injective zeta).symm.trans shift_period
  have z : zeta ^ F a.val testRoot = zeta ^ i := by
    have t : zeta ^ (F a.val testRoot - (i:ℤ)) = 1 :=
      orderOf_dvd_iff_zpow_eq_one.mp (by rw [per]; exact dvd)
    rw [zpow_sub,zpow_natCast,mul_inv_eq_one] at t
    exact t
  have phase : charVal lattice dualPhase a = (zeta : ℂ)^i := by
    change ((zeta ^ F a.val testRoot : ℂˣ) : ℂ) = _
    rw [z,Units.val_pow_eq_pow_val]
  refine ⟨intoLeech.f (latStateGen lattice 1 a),?_,fun h =>
    state_ne lattice one_ne_zero a (intoLeech.inj (h.trans (map_zero _).symm))⟩
  rw [leechDual,Inclusion.push_apply,← map_smul]
  exact congrArg intoLeech.f ((charLat_latStateGen lattice dualPhase pos 1 a).trans
    (congrArg (· • latStateGen lattice 1 a) phase))

#print axioms coprime_integral
#print axioms positive_spectrum
#print axioms dual_eigen
#print axioms integral_is_too_large
end MonsterRoute.Neighbour
