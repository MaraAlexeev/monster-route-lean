import VOA.Modularity.ZhuModularityCanonical
import Mathlib.RingTheory.SimpleRing.Matrix

/-! In a holomorphic strongly rational theory Zhu's algebra has a
single matrix factor. Its unital action on the vacuum line forces
that factor to be one by one. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

open VHat VHat.DLM3

private theorem faithful {R B : Type} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    [IsSemisimpleRing R] [Ring B] [Nontrivial B]
    (bound : finrank ℂ (R ⧸ commSpan ℂ R) ≤ 1) (f : R →+* B) : Function.Injective f := by
  classical
  have : Nontrivial R := ⟨0,1,fun e => zero_ne_one (α := B) (by
    simpa using congrArg f e)⟩
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ R
  rw [finrank_quot_commSpan_eq_of_algEquiv_pi_matrix hd e] at bound
  have pos : n ≠ 0 := by
    intro h
    subst n
    exact zero_ne_one (α := R) (e.injective (Subsingleton.elim _ _))
  have hn : n = 1 := by omega
  subst n
  let a := e.toRingEquiv.trans (RingEquiv.piUnique _)
  have : NeZero (d (default : Fin 1)) := hd _
  have inj := (f.comp a.symm.toRingHom).injective
  intro x y h
  exact a.injective (inj (by simpa using h))

theorem adj_low : IsLowestWeight (adjointModule V) 0 := by
  intro z hz
  change adjWeight V z ≠ ⊥ at hz
  by_cases h : ∃ k : ℤ, (k:ℂ) = z
  · obtain ⟨k,rfl⟩ := h
    rw [adjWeight_cast] at hz
    have nn : 0 ≤ k := le_of_not_gt fun lt => hz (V.positivity k lt)
    exact ⟨k.toNat,by rw [zero_add,← Int.cast_natCast,Int.toNat_of_nonneg nn]⟩
  exact (hz (adjWeight_eq_bot V (not_exists.mp h))).elim

theorem holomorphic_dimension (sr : StronglyRational V) (hol : Holomorphic V) :
    finrank ℂ (VOA.A V) = 1 := by
  classical
  let := instRingA V
  let := instAlgebraA V
  have cof := sr.c2Cofinite
  let pr := voaPBWBottomProjection (parabolicRepOfAMod V (regularAMod V))
  have fd := finiteDimensional_A_of_C2Cofinite V cof
  have ss := VOA.Huang.ZhuSemisimple.isSemisimpleRing_A_of_admissiblyRational pr sr.rational
  have : Finite (Φ V) := hol.1.finitelyManyIrred
  have count := finrank_quot_commSpan_le_card_Φ V fd ss
    (simpleAModsRealized_of_C2Cofinite cof pr) pr
  rw [hol.2] at count
  let E := (adjointModule V).weight 0
  have eq : E = V.grading 0 := by
    change adjWeight V 0 = _
    simpa using adjWeight_cast V 0
  have : FiniteDimensional ℂ E := (adjointModule V).finrank 0
  have dim : finrank ℂ E = 1 := by rw [eq,sr.toStronglyFinite.finrank_grading_zero_eq_one]
  have : Nontrivial E := (finrank_pos_iff_of_free ℂ E).mp (by omega)
  let f := actARingHom (zhuRingData_holds V) (adj_low V)
  have : Nontrivial (VOA.A V) := ⟨0,1,fun e => zero_ne_one (α := End ℂ E) (by
    simpa using congrArg f e)⟩
  have inj : Function.Injective (actA (adjointModule V) (adj_low V)) := faithful count f
  have le := LinearMap.finrank_le_finrank_of_injective inj
  change finrank ℂ (VOA.A V) ≤ finrank ℂ (End ℂ E) at le
  rw [Module.finrank_linearMap,dim,one_mul] at le
  exact le_antisymm le (finrank_pos (R := ℂ) (M := VOA.A V))

#print axioms holomorphic_dimension
end MonsterRoute.Heat
