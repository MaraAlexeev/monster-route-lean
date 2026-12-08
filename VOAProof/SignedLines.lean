import RadialFive
import IntegerAngles

/-! The odd polynomial counts fixed shortest lines with their signs.
It vanishes on all five interior overlaps. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest
open VOA.AffineGeneral.LatticeLie Module Fractional Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "Λ" => leech.carrier
variable {N : ℕ} {g : Aut leechVOA}

open scoped Matrix

def oddPoly {R : Type} [CommRing R] (x : R) := x^5 - 5*x^3 + 4*x

def signedMoment {R : Type} [CommRing R] (t : ℕ → R) :=
  6 * fifth t - 1800 * numerator t 3 + 65520 * numerator t 1

theorem signed_sum (S : System leech) (b : Λ →ₗ[ℤ] Λ) :
    signedMoment (traces (symmPart (matrixOf b))) =
      ∑ i, oddPoly (leech.form (S.v i) (b (S.v i)) : ℂ) := by
  let A := symmPart (matrixOf b)
  have s : Aᵀ = A := symmetric _
  obtain ⟨m1,_,m3,_⟩ := shell_moments S A s
  have t := evaluate S A 5 5670
    (fun x => by simpa using (S.moments x).2.2.2.2) _ (radial5 A s)
  norm_num [Nat.factorial] at t
  have m5 : (∑ i, sample S A i ^ 5) = 6 * fifth (traces A) := by
    linear_combination t / 3628800
  simp only [pow_one] at m1
  simp only [← value_on_line S b,oddPoly,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change signedMoment (traces A) = (∑ i, sample S A i ^ 5) - 5 * (∑ i, sample S A i ^ 3) +
    4 * ∑ i, sample S A i
  rw [m5,m3,m1,signedMoment]
  ring

theorem line_ne (S : System leech) (i : S.I) : S.v i ≠ 0 := by
  intro eq
  have h := S.norm i
  rw [eq,map_zero] at h
  simp at h

theorem interior (S : System leech) (i : S.I) (y : Λ)
    (hy : leech.form y y = 4) (p : y ≠ S.v i) (m : y ≠ -S.v i) :
    oddPoly (leech.form (S.v i) y : ℂ) = 0 := by
  obtain ⟨j,rfl|rfl⟩ := S.covers y hy
  · obtain ⟨a,b⟩ := S.bounds (show i ≠ j by rintro rfl; exact p rfl)
    generalize leech.form (S.v i) (S.v j) = n at *
    interval_cases n <;> norm_num [oddPoly]
  rw [map_neg]
  obtain ⟨a,b⟩ := S.bounds (show i ≠ j by rintro rfl; exact m rfl)
  generalize leech.form (S.v i) (S.v j) = n at *
  interval_cases n <;> norm_num [oddPoly]

theorem line_cancel (S : System leech) (i : S.I) (f : Λ →ₗ[ℤ] Λ)
    (iso : ∀ x, leech.form (f x) (f x) = leech.form x x)
    (free : ∀ x, f x = x → x = 0)
    (no4 : f (f (S.v i)) ≠ -S.v i) :
    oddPoly (leech.form (S.v i) (f (S.v i)) : ℂ) +
    oddPoly (leech.form (S.v i) (f (f (S.v i))) : ℂ) = 0 := by
  by_cases h : f (S.v i) = -S.v i
  · rw [h,map_neg f,h,neg_neg,map_neg,S.norm]
    norm_num [oddPoly]
  have a : f (S.v i) ≠ S.v i := fun e => line_ne S i (free _ e)
  have b : f (f (S.v i)) ≠ S.v i := by
    intro e
    have t := free (f (S.v i)+S.v i) (by rw [map_add,e,add_comm])
    exact h (eq_neg_of_add_eq_zero_left t)
  rw [interior S i _ ((iso _).trans (S.norm i)) a h,
    interior S i _ ((iso _).trans ((iso _).trans (S.norm i))) b no4,add_zero]

#print axioms signed_sum
#print axioms line_cancel
end MonsterRoute.Canonical.Quartic
