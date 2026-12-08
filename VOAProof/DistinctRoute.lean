import DistinctCriterion
import MiddleColumn

/-! The same remaining comparisons suffice for reverse moves in
general and for the single middle column in odd Leech recognition. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.Moonshine AutMonster Products Fractional Canonical PowerSectors.Desc
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace PowerSectors.Desc.ReturnGrid
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}
    {n : ℕ} {e : ExtendsFixed g W}

theorem reverse_of_distinct (sv : StronglyRational V) (sw : StronglyRational W) (cy : Cyclic n e) :
    ∃ T : ReturnGrid e n, PositiveRows T ∧ T.MatchedForms ∧
      ((∀ d : ℕ, 0 < d → d < n → (T.atPower d).DistinctPairs) → Cyclic n T.back) := by
  obtain ⟨hn,ord,z,c,pr,oz,fx,edges⟩ := cy
  obtain ⟨T,p,_,_,forms⟩ := matched_rows sv sw hn ord pr oz fx edges
  exact ⟨T,p,forms,fun h => T.reverse_move sv.simple ord hn p
    (fun d hd lt => ((T.atPower d).distinct_iff forms sv sw).mp (h d hd lt))⟩

#print axioms reverse_of_distinct
end PowerSectors.Desc.ReturnGrid

namespace Canonical.Quartic
variable {Y Z : Obj} {n : ℕ} {g h : Aut leechVOA}
    {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

theorem distinct_middle (hy : Good Y) (hz : Good Z) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (forward : Cyclic (2*n) j) :
    ∃ T : ReturnGrid j (2*n), PositiveRows T ∧ T.MatchedForms ∧
      Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a ∧
      ((T.atPower n).DistinctPairs → point Y = moonPoint) := by
  obtain ⟨z,a,L⟩ := label_edge (X := pack leechVOA) (Z := Z) forward
  obtain ⟨T,positive,ez,ea,forms⟩ := matched_rows leech_good.2.1 hz.2.1 forward.1 forward.2.1
    L.pr L.ord L.fix L.sec
  have lab : Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a := by
    rw [ez,ea]
    exact L
  exact ⟨T,positive,forms,lab,fun h' => return_recognizes hy hz cy quiet odd comm oh neg lab
    (middle_return (X := pack leechVOA) (Z := Z) (g := g) (h := h) leech_good forward T positive
      (((T.atPower n).distinct_iff forms leech_good.2.1 hz.2.1).mp h'))⟩

#print axioms distinct_middle
end Canonical.Quartic
end MonsterRoute
end
