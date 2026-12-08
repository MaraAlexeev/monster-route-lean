import WindowEquations

/-! Propagation above the ordinary C₂ cutoff only uses leading
coefficients equal to one. It introduces no new denominators. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

def stable (g : Aut V) (N : ℕ) (S : Submodule ℂ A) : Prop :=
  ∀ (p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → gradeLE V (p+q) ≤ S →
    ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
      V.smul u (-2) v ∈ S

theorem lower_tail {p : ℕ} {q : ℤ} {u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (c : ℂ) (D : ℕ) :
    circle V u v (-2) c (D+2) - V.smul u (-2) v ∈ gradeLE V (p+q) := by
  rw [circle,sum_range_succ',Nat.cast_zero,add_zero,show cbinom c 0 = 1 by simp [cbinom],one_smul,add_sub_cancel_right]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact mem_gradeLE_of_mem_grading V (by omega) (V.smul_mem_grading hu hv _)

theorem propagate (pos : 0 < N) (per : g^N = 1) {S : Submodule ℂ A} (st : stable g N S)
    {n : ℕ} (cut : ∀ d : ℤ, n ≤ d → V.grading d ≤ O₂ V)
    (base : gradeLE V n ≤ S) : S = ⊤ := by
  have step (d : ℤ) (large : n ≤ d) (prev : gradeLE V (d-1) ≤ S) : V.grading d ≤ S := by
    have inc : Submodule.span ℂ (O₂homGenDeg V d) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,q,u,v,hu,hv,rfl,rfl⟩
      by_cases bad : q < 0
      · rw [V.positivity _ bad,Submodule.mem_bot] at hv
        rw [hv,PreVertexAlgebra.smul_zero_right]
        exact S.zero_mem
      rcases lt_trichotomy p 0 with neg|rfl|hp
      · rw [V.positivity _ neg,Submodule.mem_bot] at hu
        rw [hu,PreVertexAlgebra.smul_zero_left]
        exact S.zero_mem
      · rw [V.vacuum_grade,Submodule.mem_span_singleton] at hu
        obtain ⟨c,rfl⟩ := hu
        rw [PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_vacuum_left,
          ite_eq_right (by decide),smul_zero]
        exact S.zero_mem
      let f : A →ₗ[ℂ] A :=
        { toFun := fun x => V.smul (piHom V p x) (-2) v
          map_add' := by intros; simp only [map_add,PreVertexAlgebra.smul_add_left]
          map_smul' := by intros; simp only [map_smul,PreVertexAlgebra.smul_smul_left,RingHom.id_apply] }
      have top := Fractional.split pos per (S.comap f) (by
        intro j x hx
        have e : piHom V p x ∈ g.twistedEigenspace N j := by
          rw [← phase_eq,mem] at hx ⊢
          rw [Aut.map_piHom,hx,map_smul]
        exact st p.toNat q (by omega) (by omega)
          ((gradeLE_mono V (by omega)).trans prev) _
          (by rw [Int.toNat_of_nonneg hp.le]; exact piHom_mem _ _ _) v hv j e)
      have h : V.smul (piHom V p u) (-2) v ∈ S :=
        (show u ∈ S.comap f by rw [top]; trivial)
      rwa [piHom_of_mem V hu] at h
    exact fun _ hx => inc (O₂_inf_grading_le_span_deg V d ⟨cut d large hx,hx⟩)
  have all (k : ℕ) : gradeLE V ((k:ℤ)-1) ≤ S := by
    induction k with
    | zero => exact (gradeLE_mono V (by omega)).trans base
    | succ k ih =>
      rw [show ((k+1:ℕ):ℤ)-1 = k by omega]
      by_cases h : (n:ℤ) ≤ k
      · rw [gradeLE_split]
        exact sup_le (step _ h ih) ih
      exact (gradeLE_mono V (by omega)).trans base
  apply top_unique
  intro x _
  obtain ⟨d,h⟩ := exists_mem_gradeLE V x
  exact all (d.toNat+1) (gradeLE_mono V (by omega) h)

#print axioms propagate
end MonsterRoute.Heat
