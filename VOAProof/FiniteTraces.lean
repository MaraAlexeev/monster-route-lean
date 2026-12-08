import GroundTransport
import MoonTraceTests

/-! A finite set of finite trace vectors classifies the irreducible
lowest-weight twists at any one symmetry of a C₂-cofinite theory. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

theorem readings_of_same (pos : 0 < N) (per : g^N = 1) {s t : Sample g N}
    (eq : Same s t) (K : ℕ) : readings g (K := K) s = readings g t := by
  funext i
  exact trace_transport s t pos per eq
    (((Module.finBasis ℂ (fixedRow g i.1.val) i.2).property).1)

theorem finite_readings (cof : C2Cofinite V) (pos : 0 < N) (per : g^N = 1) (K : ℕ) :
    (Set.range (readings g (N := N) (K := K))).Finite := by
  classical
  by_contra inf
  obtain ⟨B,lim⟩ := uniform cof
  obtain ⟨s,inc,card⟩ := Set.Infinite.exists_subset_card_eq inf (B+1)
  choose D label using fun i : s => inc i.property
  have h := lim pos per D (fun i j eq => Subtype.ext
    ((label i).symm.trans ((readings_of_same pos per eq K).trans (label j))))
  rw [Fintype.card_coe,card] at h
  omega

theorem finite_classification (cof : C2Cofinite V) :
    ∃ K : ℕ, ∀ (g : Aut V) (N : ℕ), 0 < N → g^N = 1 →
      (Set.range (readings g (N := N) (K := K))).Finite ∧
      ∀ s t : Sample g N, readings g (K := K) s = readings g t ↔ Same s t := by
  obtain ⟨K,cut⟩ := common_cutoff cof
  exact ⟨K,fun g n pos per => ⟨finite_readings cof pos per K,
    fun s t => ⟨cut g n pos per s t,fun eq => readings_of_same pos per eq K⟩⟩⟩

#print axioms finite_classification
#check finite_classification
end MonsterRoute.Fractional

namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Involutions
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

/-- A common cutoff for Moonshine. At every turn the finite trace vectors
separate all twists. The outstanding placement condition can use any
reference with the same vector, even one in a different presentation. -/
theorem moon_cutoff :
    ∃ K : ℕ,
      (∀ g : Aut VnatVOA, 2 ≤ orderOf g →
        (Set.range (readings g (N := orderOf g) (K := K))).Finite ∧
        ∀ s t : Sample g (orderOf g), readings g (K := K) s = readings g t ↔ Same s t) ∧
      (MoonTests K ↔ ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬IsConj g moonSign → Recognized g) := by
  have cof := moon_good.2.1.c2Cofinite
  obtain ⟨K,cut⟩ := exists_grading_le_O₂ VnatVOA cof
  refine ⟨K,?_,moon_tests_iff cut⟩
  intro g h
  have pos : 0 < orderOf g := by omega
  have per := pow_orderOf_eq_one g
  exact ⟨finite_readings cof pos per K,fun s t =>
    ⟨same_tests pos per cut s t,fun eq => readings_of_same pos per eq K⟩⟩

#print axioms moon_cutoff
#check moon_cutoff
end MonsterRoute.Canonical
