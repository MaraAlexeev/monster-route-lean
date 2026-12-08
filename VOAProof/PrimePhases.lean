import EigenFrame
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! For prime order, integrality of just the first trace already
forces equal multiplicities. The nontrivial powers of the root
are linearly independent over the rationals. -/
noncomputable section
namespace MonsterRoute.Fractional
open Canonical Module Polynomial
variable {p : ℕ}
set_option maxHeartbeats 650000

theorem prime_independent (hp : p.Prime) :
    LinearIndependent ℚ (fun j : Fin (p-1) => root p ^ j.val) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p:ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let : NeZero (p:ℂ) := ⟨by exact_mod_cast hp.ne_zero⟩
  have deg : (minpoly ℚ (root p)).natDegree = p-1 := by
    rw [← (primitive hp.pos).minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos),
      natDegree_cyclotomic,Nat.totient_prime hp]
  have h := linearIndependent_pow (K := ℚ) (root p)
  rw [deg] at h
  exact h

theorem sum_nontrivial (hp : p.Prime) :
    ∑ j : Fin (p-1), root p ^ (j.val+1) = -1 := by
  have pr := primitive hp.pos
  have h := geom_sum_eq (pr.ne_one hp.one_lt) p
  rw [pr.pow_eq_one,sub_self,zero_div] at h
  have pos := hp.pos
  rw [show Finset.range p = Finset.range (p-1+1) by rw [Nat.sub_add_cancel pos],
    Finset.sum_range_succ',pow_zero] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => root p ^ (j+1))]
  exact eq_neg_of_add_eq_zero_left h

def mult (r : Axis → ℕ) (j : ℕ) := (Finset.univ.filter fun i => r i = j).card

theorem collect {R : Type} [CommRing R] (r : Axis → ℕ) (h : ∀ i, 0 < r i ∧ r i < p)
    (f : ℕ → R) :
    ∑ i, f (r i) = ∑ j : Fin (p-1), (mult r (j.val+1) : R) * f (j.val+1) := by
  have eq (j : Fin (p-1)) :
      (mult r (j.val+1) : R) * f (j.val+1) =
        ∑ i, if r i = j.val+1 then f (j.val+1) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨lo,hi⟩ := h i
  let a : Fin (p-1) := ⟨r i-1,by omega⟩
  rw [Finset.sum_eq_single a,ite_eq_left (show r i = a.val+1 by simp [a,Nat.sub_add_cancel lo]),
    show a.val+1 = r i by exact Nat.sub_add_cancel lo]
  · intro j _ ne
    apply ite_eq_right
    intro e
    exact ne (Fin.ext (show j.val = r i-1 by omega))
  · simp

theorem equal_mult (hp : p.Prime) (r : Axis → ℕ) (h : ∀ i, 0 < r i ∧ r i < p)
    {z : ℤ} (trace : ∑ i, root p ^ r i = (z:ℂ)) :
    ∀ j : Fin (p-1), (mult r (j.val+1) : ℤ) = -z := by
  rw [collect r h (fun k => root p ^ k)] at trace
  let m (j : Fin (p-1)) : ℚ := (mult r (j.val+1):ℚ) + z
  have rel : ∑ j, m j • root p ^ j.val = 0 := by
    apply mul_right_cancel₀ ((primitive hp.pos).ne_zero hp.pos.ne')
    simp only [Finset.sum_mul,Algebra.smul_def,m,map_add,map_natCast,map_intCast,add_mul,mul_assoc,← pow_succ,Finset.sum_add_distrib,
      ← Finset.mul_sum,trace,sum_nontrivial hp,zero_mul]
    ring
  intro j
  have eq := Fintype.linearIndependent_iff.mp (prime_independent hp) m rel j
  exact_mod_cast (eq_neg_of_add_eq_zero_left (show (mult r (j.val+1):ℚ) + z = 0 from eq))

#print axioms equal_mult
end MonsterRoute.Fractional
