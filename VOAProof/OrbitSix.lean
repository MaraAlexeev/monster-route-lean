import FixedSix
import PrimaryDescent

/-! Average one pair of primaries instead of choosing 196,883 dual
pairs. If the invariant primary spaces vanish through weight six,
the two lowering equations determine each average uniquely. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine AutMonster
variable {B : Type} [AddCommGroup B] [Module ℂ B] (V : VertexOperatorAlgebra B)
  [Fintype (Aut V)] {u v : B}

theorem averaged_pair (charge : V.centralCharge = 24) (quiet : V.grading 1 = ⊥)
    (none : NoFixedPrimary V) (p : PrimaryPair V u v) (n : ℕ) (le : n ≤ 6) :
    average V (V.smul u (3-n) v) = descendant V n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have m := V.smul_mem_grading p.1 p.2.1 (3-n)
    rw [show (2 : ℤ)+2-(3-n)-1 = n by ring] at m
    by_cases hn : 2 ≤ n
    · apply sub_eq_zero.mp
      apply none n hn le _ ((invariants V n).sub_mem (average_fixed V m) (fixed_descendant V n le))
      · rw [map_sub,average_L,pair_one p n hn,average_smul,ih (n-1) (by omega) (by omega),
          descend_one V charge n hn le,sub_self]
      · rw [map_sub,average_L,pair_two p n hn,average_smul,ih (n-2) (by omega) (by omega),
          descend_two V charge n hn le,sub_self]
    have small : n = 0 ∨ n = 1 := by omega
    rcases small with rfl|rfl
    · change average V (V.smul u 3 v) = _
      rw [p.2.2.2.2.2.2,average_vacuum,descendant]
    · rw [Int.natCast_one,quiet,Submodule.mem_bot] at m
      rw [Int.natCast_one,m]
      simp [average,descendant]

theorem average_pole (p : PrimaryPair V u v) : average V (pole V u v) ∈ poleSpace V := by
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun g _ => Submodule.subset_span ?_
  let j := asInclusion g
  refine ⟨j.f u,j.grade 2 p.1,j.f v,j.grade 2 p.2.1,?_⟩
  change j.f (pole V u v) = _
  simp only [pole,map_add,map_smul,j.hom.map_smul]

theorem orbit_six (none : NoFixedPrimary VnatVOA) :
    sixthVector VnatVOA ∈ poleSpace VnatVOA := by
  classical
  let := ConwayNorton.M8.finite_autVnat
  let := Fintype.ofFinite (Aut VnatVOA)
  obtain ⟨u,v,p⟩ := moon_primary
  have h := averaged_pair VnatVOA moon_charge VnatVOA_grading_one none p
  rw [sixth_eq,← h 6 (by decide),← h 5 (by decide),← h 4 (by decide),← average_smul]
  have e (a b) : average VnatVOA a + average VnatVOA b = average VnatVOA (a+b) := by
    simp [average,map_add,Finset.sum_add_distrib,smul_add]
  rw [e,e]
  exact average_pole VnatVOA p

#print axioms averaged_pair
#print axioms orbit_six
#check orbit_six
end MonsterRoute.Canonical.ZhuTest
