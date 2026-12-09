import RowLabels
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Normalize the primitive label by a horizontal translate. The
result gives exact integer congruences and a split support theorem
on the very same family, at arbitrary positive order. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Complex
set_option maxHeartbeats 1800000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J]
    {n : ℕ} [NeZero n] {D : RowData J}

def root (n : ℕ) := exp (2 * (Real.pi : ℂ) * I / n)

theorem primitive_root (n : ℕ) [NeZero n] : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem root_step : root (n^2) ^ n = root n := by
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [root,root,← exp_nat_mul,Nat.cast_pow]
  congr 1
  field_simp

namespace Axis
variable (B : Axis D n)

theorem find : ∃ Q : Translation D, B.P.ratio (Q.p 0) = root n := by
  have step (j : ZMod n) : root n ^ (j+1).val = root n * root n ^ j.val := by
    rw [ZMod.val_add,← pow_eq_pow_mod _ (primitive_root n).pow_eq_one,pow_add]
    have one : root n ^ (1 : ZMod n).val = root n := by
      rw [ZMod.val_one_eq_one_mod,← pow_eq_pow_mod _ (primitive_root n).pow_eq_one,pow_one]
    rw [one,mul_comm]
  obtain ⟨x,e⟩ := B.occupied (fun j => root n ^ j.val) (by simp) _ step
  obtain ⟨Q,q⟩ := B.primitive x (by rw [e]; exact primitive_root n)
  exact ⟨Q,by rw [q,e]⟩

theorem normal : ∃ (Q : Translation D) (t : ℕ), t < n ∧
    B.P.ratio (Q.p 0) = root n ∧ D.T (Q.p 0) / D.T 0 = root (n^2)^t := by
  obtain ⟨Q,e⟩ := B.find
  obtain ⟨k,lt,h⟩ := (primitive_root (n^2)).eq_pow_of_pow_eq_one (B.torsion Q)
  have d : k/n < n := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by simpa [pow_two] using lt)
  let j := n - k/n
  let R := B.P.power j
  refine ⟨R.compose Q,k%n,Nat.mod_lt _ (NeZero.pos n),?_,?_⟩
  · change B.P.ratio (R.p (Q.p 0)) = _
    have z : B.P.ratio (R.p 0) = 1 :=
      (B.neutral _).mpr ⟨j,(B.along j).symm⟩
    rw [Translation.rate,z,one_mul,e]
  change D.T ((B.P.power j).p (Q.p 0)) / D.T 0 = _
  have a : root (n^2)^k = root n ^ (k/n) * root (n^2) ^ (k%n) := by
    conv_lhs => rw [← Nat.mod_add_div k n]
    rw [pow_add,pow_mul,root_step,mul_comm]
  rw [B.phase,e,mul_div_assoc,← h,a,← mul_assoc,← pow_add,
    show j + k/n = n from Nat.sub_add_cancel d.le,(primitive_root n).pow_eq_one,one_mul]

private theorem residue {w : ℂ} {t i j : ℕ}
    (eq : exp (2 * (Real.pi : ℂ) * I * w) =
      (root (n^2)^t)^(i^2) * root n ^ (i*j)) :
    ∃ b : ℤ, (n:ℂ)^2 * (w-b) = ((n*i*j+i^2*t:ℕ):ℂ) := by
  rw [root,root,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,
    exp_eq_exp_iff_exists_int] at eq
  obtain ⟨b,h⟩ := eq
  refine ⟨b,?_⟩
  have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast at h ⊢
  field_simp at h
  linear_combination h

theorem table (weight : J → ℂ)
    (tw : ∀ x, D.T x / D.T 0 = exp (2 * (Real.pi : ℂ) * I * weight x)) :
    ∃ (L : ZMod n × ZMod n ≃ J) (t : ℕ), t < n ∧
      (∀ j, L (0,j) = B.H j) ∧
      (∀ x y, D.N (B.P.p 0) (L x) (L y) = if y = (0,1) + x then 1 else 0) ∧
      (∀ i j : ℕ, i < n → j < n → ∃ b : ℤ,
        (n:ℂ)^2 * (weight (L (i,j)) - b) = ((n*i*j+i^2*t:ℕ):ℂ)) ∧
      (t = 0 → ∀ x y z, D.N (L x) (L y) (L z) = if z = x+y then 1 else 0) := by
  obtain ⟨Q,t,lt,g,a⟩ := B.normal
  have pr : IsPrimitiveRoot (B.P.ratio (Q.p 0)) n := by rw [g]; exact primitive_root n
  let L := Equiv.ofBijective _ (B.bijective Q pr)
  refine ⟨L,t,lt,?_,?_,?_,?_⟩
  · intro j
    change (Q.power (0 : ZMod n).val).p (B.H j) = _
    rw [ZMod.val_zero]
    rfl
  · rintro ⟨i,j⟩ y
    have e : B.P.p (L (i,j)) = L ((0,1)+(i,j)) := by
      change B.P.p ((Q.power i.val).p (B.H j)) = (Q.power (0+i).val).p (B.H (1+j))
      rw [B.P.exchange,B.advance,zero_add,add_comm j]
    rw [B.P.rule,e]
    simp only [L.injective.eq_iff]
  · intro i j hi hj
    have h := B.twist Q i j
    rw [tw,a,g,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
    exact residue h
  · intro z x y u
    have one : D.T (Q.p 0) / D.T 0 = 1 := by rw [a,z,pow_zero]
    have h := B.split Q pr one x y (L u)
    change D.N (L x) (L y) (L u) = if L u = L (x+y) then 1 else 0 at h
    simpa only [L.injective.eq_iff] using h

#print axioms normal
#print axioms table
end Axis
end MonsterRoute.Fusion.RowData
