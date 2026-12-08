import ThreePoint
import VOA.Core.QuasiPrimaryDecomp

/-! Translation of the three-point series into the opposite order.
The calculation checks the L₁ identity appropriate to quasi-primary
insertions. It does not assume a field in the new order. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

private theorem tower {q : ℤ} {v} (hv : v ∈ V.grading q) (j : ℕ) :
    V.L 1 ((V.L (-1)^(j+1)) v) =
      (V.L (-1)^(j+1)) (V.L 1 v) +
      (((j:ℂ)+1)*(2*q+j)) • (V.L (-1)^j) v := by
  induction j with
  | zero => simpa using L1_Lneg1_grading V hv
  | succ j ih =>
    rw [pow_succ' _ (j+1),End.mul_apply,End.mul_apply,L1_Lneg1_grading V (Lneg1_pow_mem V hv _),
      ih,map_add,map_smul]
    push_cast
    rw [← End.mul_apply (V.L (-1)) (V.L (-1)^j),← pow_succ']
    module

def divided (V : VertexOperatorAlgebra A) (j : ℕ) : End ℂ A :=
  (j.factorial:ℂ)⁻¹ • V.L (-1)^j

private theorem divided_succ {q : ℤ} {v} (hv : v ∈ V.grading q) (j : ℕ) :
    V.L 1 (divided V (j+1) v) =
      divided V (j+1) (V.L 1 v) + (2*(q:ℂ)+j) • divided V j v := by
  have a : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have b : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  simp only [divided,LinearMap.smul_apply,map_smul,tower hv,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,smul_add,smul_smul]
  congr 2
  field_simp

/-- Coefficient of output weight d after multiplication by exp(z L₋₁).
The common fractional power of z is suppressed. -/
def translatedSeries (V : VertexOperatorAlgebra A) (f : ℤ → A) (d : ℕ) :=
  ∑ j ∈ range (d+1), divided V j (f ((d:ℤ)-j))

theorem translated_grade {f : ℤ → A} (wt : ∀ d, f d ∈ V.grading d) (d : ℕ) :
    translatedSeries V f d ∈ V.grading d := by
  apply Submodule.sum_mem
  intro j _
  have t := Lneg1_pow_mem V (wt ((d:ℤ)-j)) j
  rw [sub_add_cancel] at t
  exact (V.grading d).smul_mem _ t

theorem translated_live {f : ℤ → A} (live : ∃ d : ℕ, f d ≠ 0) :
    ∃ d, translatedSeries V f d ≠ 0 := by
  classical
  let d := Nat.find live
  refine ⟨d,?_⟩
  unfold translatedSeries
  rw [sum_eq_single 0]
  · simpa [divided,d] using Nat.find_spec live
  · intro j hj nj
    have le := mem_range.mp hj
    have h : f ((d-j:ℕ):ℤ) = 0 := not_ne_iff.mp (Nat.find_min live (show d-j < d by omega))
    rw [Nat.cast_sub (by omega : j ≤ d)] at h
    rw [h,map_zero]
  · simp

/-- The lowering coefficient changes from (m-h-d+1) to (m-h+d-1).
For quasi-primary inputs the latter is the coefficient for the field
with the weight m input acting on the weight h input. -/
theorem translated_ward {f : ℤ → A} (wt : ∀ d, f d ∈ V.grading d)
    (m h : ℂ) (ward : ∀ d, V.L 1 (f d) = (m-h-d+1) • f (d-1)) (d : ℕ) :
    V.L 1 (translatedSeries V f (d+1)) =
      (m-h+d) • translatedSeries V f d := by
  let t := ((d+1:ℕ):ℤ)
  let a := fun j : ℕ => divided V j (V.L 1 (f (t-j)))
  let b := fun j : ℕ => V.L 1 (divided V j (f (t-j))) - a j
  have last : a (d+1) = 0 := by
    have z := wt (-1)
    rw [V.positivity _ (by decide),Submodule.mem_bot] at z
    simp [a,t,ward,z]
  have first : b 0 = 0 := by simp [b,a,divided]
  unfold translatedSeries
  rw [map_sum]
  have split : (∑ j ∈ range (d+1+1), V.L 1 (divided V j (f (t-j)))) =
      (∑ j ∈ range (d+1+1), a j) + ∑ j ∈ range (d+1+1), b j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp [b]
  rw [split,sum_range_succ a,last,add_zero,sum_range_succ' b,first,add_zero,
    ← sum_add_distrib,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  unfold b a
  rw [divided_succ (wt _),add_sub_cancel_left,ward,map_smul,
    show t-((j+1:ℕ):ℤ) = (d:ℤ)-j by unfold t; omega,
    show t-j-1 = (d:ℤ)-j by unfold t; omega]
  unfold t
  push_cast
  module


private theorem translated_phase {g : Aut V} {a : ℂ} {f : ℤ → A}
    (ph : ∀ d, f d ∈ part g a) (d : ℕ) : translatedSeries V f d ∈ part g a := by
  have step {v} (hv : v ∈ part g a) : V.L (-1) v ∈ part g a := by
    apply mem.mpr
    change g (V.smul V.conformalVector _ v) = a • V.smul V.conformalVector _ v
    rw [g.map_smul',g.map_omega,mem.mp hv,PreVertexAlgebra.smul_smul_right]
  have powers (j : ℕ) (t : ℤ) : (V.L (-1)^j) (f t) ∈ part g a := by
    induction j with
    | zero => simpa using ph t
    | succ j ih => rw [pow_succ',End.mul_apply]; exact step ih
  exact (part g a).sum_mem fun j _ => (part g a).smul_mem _ (powers j _)

variable {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}

/-- For a homogeneous pair, align all horizontal test numerators,
translate at the output, and obtain a nonzero sequence of the correct
phase with the reversed L₁ recurrence. The full Jacobi identity in this
order is a separate question. -/
theorem reverse_series (data : ThreePoints F Q s r P z b) (pos : 0 < n)
    (na : a ≠ 0) (ra : a^n = 1) {x y h m}
    (hx : r x = a • x) (wx : x ∈ s.twist.weight h) (nx : x ≠ 0)
    (hy : y ∈ part z b⁻¹) (my : y ∈ W.grading m) (ny : y ≠ 0) :
    ∃ (k : ℤ) (f : ℤ → A), (k:ℂ)/n = h-m-1 ∧
      (∀ d v, Rotates F Q s P z a b x y (k+d*n) d v ↔ v = f d) ∧
      (∃ d, translatedSeries V f d ≠ 0) ∧
      ∀ d : ℕ, translatedSeries V f d ∈ V.grading d ∧ translatedSeries V f d ∈ part g a ∧
        V.L 1 (translatedSeries V f (d+1)) = ((m:ℂ)-h+d) • translatedSeries V f d := by
  obtain ⟨T,hT⟩ := data a na ra
  obtain ⟨ward,rot,live,rule⟩ := hT y hy x hx
  obtain ⟨l,j,nz⟩ := live nx ny
  have eq := rule _ _ wx my l j nz
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let k := l-j*n
  have base : (k:ℂ)/n = h-m-1 := by
    unfold k
    push_cast
    rw [sub_div,mul_div_cancel_right₀ _ nn]
    linear_combination -eq
  let f := fun d : ℤ => T (k+d*n) d y x
  have spec (d) : Rotates F Q s P z a b x y (k+d*n) d (f d) := (rot _ _ _).mpr rfl
  have wt := fun d => (spec d).1
  have nonneg : 0 ≤ j := by
    by_contra! neg
    have t := ((rot l j _).mpr rfl).1
    rw [V.positivity j neg,Submodule.mem_bot] at t
    exact nz t
  have some_live : ∃ d : ℕ, f d ≠ 0 :=
    ⟨j.toNat,by unfold f; rw [Int.toNat_of_nonneg nonneg,show k+j*n = l by unfold k; ring]; exact nz⟩
  have lower (d : ℤ) : V.L 1 (f d) = ((m:ℂ)-h-d+1) • f (d-1) := by
    unfold f
    rw [ward,show k+d*n-n = k+(d-1)*n by ring]
    push_cast
    rw [add_div,base,mul_div_cancel_right₀ _ nn]
    congr 1
    ring
  exact ⟨k,f,base,fun d => rot _ d,translated_live some_live,fun d =>
    ⟨translated_grade wt d,translated_phase (fun j => (spec j).2.1) d,translated_ward wt m h lower d⟩⟩

/-- In the negative column the vertical numerator is 2(m+h-d-1).
It is integral and has parity i. As d increases it decreases by two,
so the candidate series is lower truncated in the half-mode convention. -/
theorem half_indices (pos : 0 < n)
    {s : Sample (g^i) (2*n)} {r : End ℂ s.carrier} (row : Row s r)
    {x h} (hx : r x = (-1:ℂ) • x) (wx : x ∈ s.twist.weight h) (nx : x ≠ 0)
    (m : ℤ) :
    ∃ q : ℤ, q % 2 = (i:ℤ) % 2 ∧
      ∀ d : ℕ, ((q-2*(d:ℤ):ℤ):ℂ) = 2*((m:ℂ)+h-d-1) := by
  have pr := Fractional.primitive (show 0 < 2*n by omega)
  have mid : Fractional.root (2*n) ^ n = -1 := by
    have sq : (Fractional.root (2*n)^n)^2 = 1 := by
      rw [← pow_mul,mul_comm n 2,pr.pow_eq_one]
    exact (sq_eq_one_iff.mp sq).resolve_left (pr.pow_ne_one_of_pos_of_lt pos.ne' (by omega))
  have mem' : x ∈ piece s r ⟨n,by omega⟩ := End.mem_eigenspace_iff.mpr (by simpa [mid] using hx)
  obtain ⟨t,wt⟩ := row.weight ⟨n,by omega⟩ _ _ wx mem' nx
  refine ⟨i+2*(m+t-1),by omega,fun d => ?_⟩
  rw [wt]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [Nat.cast_mul,Nat.cast_ofNat,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
  field_simp
  ring

#print axioms reverse_series
#print axioms half_indices

#print axioms translated_grade
#print axioms translated_live
#print axioms translated_ward
end MonsterRoute.PowerSectors
end
