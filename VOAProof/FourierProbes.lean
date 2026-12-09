import ThreeTests

/-! Passing to Fourier coordinates preserves the ability to probe each
label by a linear combination of test columns. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion
variable {p : ℕ} [hp : Fact p.Prime]

def changeBasis (p : ℕ) [Fact p.Prime] : (Plane p → ℂ) →ₗ[ℂ] (Plane p → ℂ) where
  toFun v := fourier (fun a j => v (a,j))
  map_add' v w := by
    funext x
    simp [fourier,traceRow,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp [fourier,traceRow,Finset.mul_sum,mul_left_comm]

theorem onto : Function.Surjective (changeBasis p) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  intro v w eq
  funext ⟨a,j⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℂ) ≠ 0)
  rw [← extract (fun a j => v (a,j)),← extract (fun a j => w (a,j))]
  exact Finset.sum_congr rfl fun b _ => congrArg (fun t => ZMod.stdAddChar (b*(-j))*t)
    (congrFun eq (a,b))

theorem probes_of_span {I : Type} (v : I → Plane p → ℂ)
    (span : ∀ w, w ∈ Submodule.span ℂ (Set.range v))
    (g : I → Plane p → ℂ) (x : Plane p) :
    ∃ t : Columns (fun i => changeBasis p (v i)) g, t.val.1 = delta x := by
  let S := Columns (fun i => changeBasis p (v i)) g
  let L := LinearMap.fst ℂ (Plane p → ℂ) (Plane p → ℂ)
  have all : Submodule.span ℂ (Set.range v) ≤ (S.map L).comap (changeBasis p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(changeBasis p (v i),g i), Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  obtain ⟨w,hw⟩ := onto (delta x)
  obtain ⟨u,hu,e⟩ := all (span w)
  exact ⟨⟨u,hu⟩,e.trans hw⟩

#print axioms probes_of_span
end MonsterRoute.Three
