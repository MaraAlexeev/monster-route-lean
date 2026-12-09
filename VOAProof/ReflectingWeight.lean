import ScalarCharacters
import QuietPrime
import ModuleGrades

/-! Only ordinary scalar convergence and the S matrix are analytic
inputs. The other conditions concern the dimensions of individual grades. -/
noncomputable section
namespace MonsterRoute.Torsion
variable {p : ℕ} [hp : Fact p.Prime]

def entries (d : Table p) : ArrayFn p := fun z a j => scalar p (d a j) z

structure Inversion (d : Table p) : Prop where
  conv : ∀ a j, Converges p (d a j)
  S : ∀ z ∈ upper, entries d (-z⁻¹) = splitS (entries d z)

theorem Grades.integral {d : Table p} (g : Grades d) (j : ZMod p)
    (i : ℤ) (lo : -(p : ℤ) < i) (hi : i < 0) : d 0 j i = 0 := by
  by_contra ne
  have e : (i : ZMod p) = 0 := by simpa using g.residue 0 j i ne
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp e
  rcases le_or_gt k (-1) with le | gt
  · have := mul_le_mul_of_nonneg_left le (Int.natCast_nonneg p)
    rw [← hk, mul_neg_one] at this
    omega
  · have := mul_nonneg (Int.natCast_nonneg p) (show 0 ≤ k by omega)
    omega

theorem scalar_poles {d : Table p} (g : Grades d) (h : Inversion d)
    {a : ZMod p} (ha : a ≠ 0) (j : ZMod p) (k : ℕ) (pos : 0 < k) :
    d a j (-(k : ℤ)) = if k = 1 ∧ j = -1/a then 1 else 0 := by
  choose f ev hs using fun a j => scalar_line (h.conv a j)
  let c : Characters (entries d) :=
    ⟨d,f,ev,hs,g.residue,g.vacuum,g.integral,g.quiet⟩
  have law : SplitLaw (entries d) := by
    refine ⟨fun a j => scalar_hol (h.conv a j), h.S, ?_⟩
    intro z _
    funext b l
    exact scalar_T b l (g.residue b l) z
  exact quiet_prime c law ha j k pos

open VOA Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {L : ZMod p × ZMod p → LWModule U}

/-- The exact input needed by the one-coset reflection. -/
theorem reflecting_dimension (s : Spectrum L) (h : Inversion (dimensions L))
    (q : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥) :
    finrank ℂ ((L (1,-1)).isMod.weight (1-1/(p:ℂ))) = 1 := by
  have t := scalar_poles (s.grades q) h (one_ne_zero : (1:ZMod p) ≠ 0) (-1) 1 (by decide)
  rw [dimensions, show level p (-((1:ℕ):ℤ)) = 1-1/(p:ℂ) by simp [level,sub_eq_add_neg,neg_div]] at t
  simpa using t

theorem reflecting_weight (s : Spectrum L) (h : Inversion (dimensions L))
    (q : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥) :
    (L (1,-1)).isMod.weight (1-1/(p:ℂ)) ≠ ⊥ := by
  intro e
  have t := reflecting_dimension s h q
  rw [e,finrank_bot] at t
  exact Nat.zero_ne_one t

#print axioms reflecting_dimension
#print axioms reflecting_weight
#print axioms Grades.integral
#print axioms scalar_poles
end MonsterRoute.Torsion
