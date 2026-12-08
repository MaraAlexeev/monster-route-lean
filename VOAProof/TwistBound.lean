import TwistDescent

/-! The number of inequivalent irreducible twists admitting lowest
weights is at most the dimension of the ordinary C₂ quotient. Choose
representatives separately in each degree, then descend in weight. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

variable {I : Type} [Fintype I] (D : I → Sample g N)

theorem bound (cof : C2Cofinite V) (pos : 0 < N) (per : g^N = 1)
    (distinct : ∀ i j, Same (D i) (D j) → i = j) :
    Fintype.card I ≤ finrank ℂ (A ⧸ O₂ V) := by
  let _ : FiniteDimensional ℂ (A ⧸ O₂ V) := cof
  obtain ⟨K,cut⟩ := exists_grading_le_O₂ V cof
  let q := (O₂ V).mkQ
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  have back (x) : q (s (q x)) = q x := LinearMap.congr_fun hs _
  let rep := fun d => (piHom V d).comp (s.comp (q.comp (piHom V d)))
  let L := ∑ i ∈ Finset.range K, (Z D (i:ℤ)).comp (rep (i:ℤ))
  have van : O₂ V ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker]
    unfold L
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have t : q (piHom V i x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (piHom_maps_O₂ V i hx)
    simp only [rep,LinearMap.comp_apply,t,map_zero]
  let F := (O₂ V).liftQ L van
  have top : LinearMap.range F = ⊤ := by
    apply detect D pos per distinct
    intro d
    induction d using WellFounded.induction (measure fun i : ℤ => (i+1).toNat).wf with
    | h d ih =>
      intro x hx
      by_cases neg : d < 0
      · rw [V.positivity _ neg,Submodule.mem_bot] at hx
        rw [hx,map_zero]; exact Submodule.zero_mem _
      have small := lower D pos per (d := d) (LinearMap.range F)
        (fun i hi => ih i (show (i+1).toNat < (d+1).toNat by omega))
      by_cases big : (K:ℤ) ≤ d
      · exact small x ⟨cut d big hx,hx⟩
      let y := piHom V d (s (q x))
      have correction : x-y ∈ O₂ V := by
        have e : x - s (q x) ∈ O₂ V := (Submodule.Quotient.mk_eq_zero _).mp
          (show q (x - s (q x)) = 0 by rw [map_sub,back,sub_self])
        simpa only [map_sub,piHom_of_mem V hx,y] using piHom_maps_O₂ V d e
      have m : Z D d y ∈ LinearMap.range F := by
        refine ⟨q x,?_⟩
        change L x = _
        unfold L
        rw [LinearMap.sum_apply,Finset.sum_eq_single d.toNat]
        · simp only [rep,LinearMap.comp_apply,Int.toNat_of_nonneg (le_of_not_gt neg),piHom_of_mem V hx,y]
        · intro i _ ne
          have e : d ≠ (i:ℤ) := by omega
          simp only [rep,LinearMap.comp_apply,piHom_of_mem_ne V e hx,map_zero]
        · intro h
          exact (h (Finset.mem_range.mpr (by omega))).elim
      have t := small _ ⟨correction,(V.grading d).sub_mem hx (piHom_mem V _ _)⟩
      simpa only [map_sub,sub_add_cancel] using (LinearMap.range F).add_mem t m
  simpa using LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp top)

theorem uniform (cof : C2Cofinite V) :
    ∃ B : ℕ, ∀ {N} {g : Aut V}, 0 < N → g^N = 1 →
      ∀ {I : Type} [Fintype I] (D : I → Sample g N), (∀ i j, Same (D i) (D j) → i = j) →
        Fintype.card I ≤ B :=
  ⟨finrank ℂ (A ⧸ O₂ V),by intro N g pos per I _ D t; exact bound D cof pos per t⟩

#print axioms bound
#check bound
#print axioms uniform
end MonsterRoute.Fractional
