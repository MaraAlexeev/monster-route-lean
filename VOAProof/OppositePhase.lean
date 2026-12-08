import EigenFrame

/-! Nondegeneracy supplies the opposite phase. Every supported positive mode number is therefore a sum of creation increments. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (F : Frame V) (r : Axis → ℕ)
  (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i))

include ph in
theorem opposite_phase (pos : 0 < N) (i : Axis) : ∃ j, r i + r j = N := by
  have e : ∃ j, F.p (F.b j) (F.b i) ≠ 0 := by
    by_contra! h
    exact F.b.ne_zero i (F.detect _ h)
  obtain ⟨j,nz⟩ := e
  have x := (ph i).2.2
  have y := (ph j).2.2
  rw [← phase_eq] at x y
  have m := multiply y x 1
  rw [F.pair,mem,map_smul,g.map_vacuum,smul_comm] at m
  have t := smul_right_injective _ nz m
  have v : V.vacuum ≠ 0 := by
    intro h
    have z := F.unit
    rw [h,map_zero] at z
    exact zero_ne_one z
  have eq : root N ^ (r i+r j) = 1 := by
    rw [pow_add,mul_comm]
    exact smul_left_injective ℂ v (t.symm.trans (one_smul ℂ _).symm)
  obtain ⟨k,hk⟩ := ((primitive pos).pow_eq_one_iff_dvd _).mp eq
  obtain ⟨a,b,_⟩ := ph i
  obtain ⟨c,d,_⟩ := ph j
  refine ⟨j,?_⟩
  rcases k with _|_|k
  · simp at hk; omega
  · simpa using hk
  · rw [Nat.mul_succ,Nat.mul_succ] at hk
    omega

include ph in
theorem lowering_sum (pos : 0 < N) (i : Axis) (k : ℤ) (hk : 0 < k)
    (modulo : (k+r i)%(N:ℤ) = 0) :
    ∃ l : List Axis, ((l.map r).sum:ℤ) = k := by
  obtain ⟨j,pair⟩ := opposite_phase F r ph pos i
  obtain ⟨m,hm⟩ := Int.dvd_of_emod_eq_zero modulo
  have p : 0 < m := pos_of_mul_pos_right (by rw [← hm]; omega) (by omega : (0:ℤ) ≤ N)
  have sum (n : ℕ) : ∃ l : List Axis, (l.map r).sum = r j + N*n := by
    induction n with
    | zero => exact ⟨[j],by simp⟩
    | succ n ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨i::j::l,by rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hl,Nat.mul_succ]; omega⟩
  obtain ⟨l,hl⟩ := sum (m-1).toNat
  refine ⟨l,?_⟩
  rw [hl,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (by omega),mul_sub,mul_one]
  omega

#print axioms opposite_phase
#print axioms lowering_sum
end MonsterRoute.Fractional
