import UniversalWard
import EnergyReading

/-! The same nonzero scalar works for all states and all temperatures. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

theorem common (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V) :
    ∃ d : disk N, d ≠ 0 ∧ controlled g d = ⊤ := by
  classical
  have van := (Canonical.ZhuTest.dimension_iff sr.toStronglyFinite.vacuum_ne_zero).mp
    (holomorphic_dimension V sr hol)
  obtain ⟨n,cut⟩ := exists_grading_le_O₂ V sr.c2Cofinite
  obtain ⟨D,big,cover⟩ := full_window V sr.c2Cofinite van n
  let E := gradeLE V (D:ℤ)
  have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr (by
    simpa [E] using small_fg V (D+1))
  obtain ⟨P,hp⟩ := E.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr E.subtype_injective)
  have inv : retracts V P := fun x => LinearMap.congr_fun hp x
  have v : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  let b := Module.finBasis ℂ E
  have h (i) : ∃ d : disk N, d ≠ 0 ∧ (b i).val ∈ controlled g d := by
    obtain ⟨T,inc,_,d,c,dn,ratio⟩ := window_ratio V P g N inv cover pos per (b i)
    refine ⟨d,dn,c,?_⟩
    intro B _ _ f L sol
    have t := ward_window sol P inv
    have eq := ratio _ _ _ (fun r hr => t r (inc hr))
    simp only [LinearMap.comp_apply,returns V P inv v] at eq
    exact eq
  choose d nz good using h
  let a := ∏ i, d i
  refine ⟨a,Finset.prod_ne_zero_iff.mpr (fun i _ => nz i),?_⟩
  apply propagate pos per (controlled_stable pos a) cut
  apply le_trans (gradeLE_mono V (by omega : (n:ℤ) ≤ D))
  have inc : Submodule.span ℂ (Set.range b) ≤ (controlled g a).comap E.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (b i).val ∈ controlled g (∏ j, d j)
    rw [← mul_prod_erase univ d (mem_univ i)]
    exact enlarge (good i) _
  rw [b.span_eq] at inc
  exact fun x hx => inc (show (⟨x,hx⟩ : E) ∈ ⊤ from trivial)

#print axioms common
end MonsterRoute.Heat
