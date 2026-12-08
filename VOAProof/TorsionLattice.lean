import UpperPrimitive
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-! Modular changes of basis for the actual lattice sum. The horizontal
Fourier comparison is a separate question. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex

def periods (z : ℂ) (hz : z ∈ upper) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b eq
    have h := congrArg Complex.im eq
    simp at h
    have ha : a = 0 := h.resolve_right
      (ne_of_gt (show 0 < z.im from hz))
    subst a
    simpa using eq

def diffTerm (w l : ℂ) := 1 / (w-l)^2 - 1/l^2

def latticeSum (z w : ℂ) := ∑' mn : ℤ × ℤ, diffTerm w (mn.1*z + mn.2)

theorem lattice_hasSum {z : ℂ} (hz : z ∈ upper) (w : ℂ) :
    HasSum (fun mn : ℤ × ℤ => diffTerm w (mn.1*z + mn.2))
      ((periods z hz).weierstrassP w) := by
  let L := periods z hz
  have h := L.latticeEquivProd.toEquiv.symm.hasSum_iff.mpr (L.hasSum_weierstrassP w)
  apply h.congr_fun
  intro v
  symm
  change diffTerm w (L.latticeEquivProd.symm v).1 = _
  rw [L.latticeEquiv_symm_apply]
  change diffTerm w (v.1*z + v.2*1) = _
  rw [mul_one]

theorem actual_wp {z : ℂ} (hz : z ∈ upper) (w : ℂ) :
    latticeSum z w = (periods z hz).weierstrassP w :=
  (lattice_hasSum hz w).tsum_eq

theorem shift_lattice {z : ℂ} (hz : z ∈ upper) (w : ℂ) (m n : ℤ) :
    latticeSum z (w + (m*z+n)) = latticeSum z w := by
  let L := periods z hz
  have h : (m:ℂ)*z+n ∈ L.lattice := PeriodPair.mem_lattice.mpr
    ⟨m,n,by change (m:ℂ)*z + n*1 = _; ring⟩
  rw [actual_wp hz, actual_wp hz]
  exact L.weierstrassP_add_coe w ⟨_,h⟩

private def shear : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun v := (v.1,v.1+v.2)
  invFun v := (v.1,v.2-v.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

private def quarter : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun v := (v.2,-v.1)
  invFun v := (-v.2,v.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem lattice_T (z w : ℂ) : latticeSum (z+1) w = latticeSum z w := by
  unfold latticeSum
  rw [← shear.tsum_eq (fun v : ℤ × ℤ => diffTerm w (v.1*z+v.2))]
  apply tsum_congr
  intro v
  change diffTerm w _ = diffTerm w (v.1*z+((v.1+v.2 : ℤ) : ℂ))
  rw [Int.cast_add]
  congr 1
  ring

theorem lattice_S {z : ℂ} (nz : z ≠ 0) (w : ℂ) :
    latticeSum (-z⁻¹) (w/z) = z^2 * latticeSum z w := by
  unfold latticeSum
  rw [← quarter.tsum_eq (fun v : ℤ × ℤ => diffTerm w (v.1*z+v.2)), ← tsum_mul_left]
  apply tsum_congr
  intro v
  change diffTerm _ _ = z^2 * diffTerm w (v.2*z+((-v.1 : ℤ) : ℂ))
  rw [Int.cast_neg, show (v.1:ℂ)*(-z⁻¹)+v.2 = ((v.2:ℂ)*z + -v.1)/z by field_simp; ring]
  unfold diffTerm
  rw [← sub_div, div_pow, div_pow, one_div, one_div, inv_div, inv_div, mul_sub]
  simp only [div_eq_mul_inv, one_mul]

#print axioms lattice_hasSum
#print axioms shift_lattice
#print axioms lattice_T
#print axioms lattice_S
end MonsterRoute.Torsion
