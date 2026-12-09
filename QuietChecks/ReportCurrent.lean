import CopyTrace
import FusionApplication
import PrimeGenerators

/-! Discharge the actual Current premise of the subdivision theorem.
The report gives both endpoints and the whole split family. No
reflection extension and no on-sum existence assumption is used
to find the weight. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Three MonsterRoute.Torsion
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {D : Data}

theorem report_current
    (input : ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (U : Obj) (L : Label p → LWModule U.V),
      Report (Shared D) p U L → AdmissiblyRational U.V ∧ Fusion.HuangAt U.V (Label p)) :
    Current (Report (Shared D)) := by
  intro p hp _ U L r fin charge quiet
  obtain ⟨rat,law⟩ := input p U L r
  have sr := r.strong rat
  obtain ⟨X,hx,⟨A⟩⟩ := r.source
  obtain ⟨B⟩ := r.vertical
  have s : Spectrum L := by
    refine ⟨fun a j => r.ordinary.residue (a,j), ?_, r.unit⟩
    intro a j w live le
    obtain ⟨eq,z⟩ := r.positive (a,j) w live le
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,z⟩
  let data : Fusion.ArrayData L :=
    ⟨r.ordinary.simple,r.ordinary.full,r.ordinary.faithful⟩
  have inv := Fusion.normalized law data sr s charge r.given.fusion
    (source_realized (A.asSum horizIndex) hx.2.1 hx.2.2 fin s r.ordinary.simple)
    (target_realized B.copy B.good fin s r.ordinary.simple)
  exact prime_current s fin charge inv quiet

theorem through_generators {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeCovers) (split : GeneratorTables D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D)))
    (input : ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (U : Obj) (L : Label p → LWModule U.V),
      Report (Shared D) p U L → AdmissiblyRational U.V ∧ Fusion.HuangAt U.V (Label p)) :
    Goal G :=
  from_generators iso prime split uniq mirror (report_current input)

#print axioms report_current
#print axioms through_generators
end MonsterRoute.Canonical.Subdivision
