import RawRegularity
import ZhuDimension
import HolomorphicZhu

/-! The two raw relation spaces are independent of all choices of
normalizing cochain. Thus the raw linear tests are exact. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum Fractional.Column
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {N : ℕ} [NeZero N]
    {D : Gluing.Fields (ZMod N) A} (C : Gluing.Conformal D) (S : D.P.Solution)

theorem rawC2_eq : rawC2 D = O₂ (C.build S) := by
  refine le_antisymm (rawC2_le C S) (Submodule.span_le.mpr ?_)
  rintro _ ⟨u,v,rfl⟩
  let P := (normalizedLine C S).toBlocks
  change (C.build S).smul u (-2) v ∈ rawC2 D
  refine P.total_of_add u (fun x => (C.build S).smul x (-2) v ∈ rawC2 D)
    (fun _ _ h t => by rw [(C.build S).smul_add_left]; exact (rawC2 D).add_mem h t) (fun i => ?_)
  refine P.total_of_add v (fun y => (C.build S).smul (D.proj i u) (-2) y ∈ rawC2 D)
    (fun _ _ h t => by rw [(C.build S).smul_add_right]; exact (rawC2 D).add_mem h t) (fun j => ?_)
  obtain ⟨a,_,e⟩ := (C.extends_build S).2.2.2.2.2 i j
  change (C.build S).smul (D.proj i u) (-2) (D.proj j v) ∈ rawC2 D
  rw [e _ _ (D.idem i u) (D.idem j v)]
  exact (rawC2 D).smul_mem _ (Submodule.subset_span ⟨i,j,_,_,D.idem i u,D.idem j v,rfl⟩)

theorem rawO_eq : rawO C = O (C.build S) := by
  refine le_antisymm (rawO_le C S) ?_
  rw [O_eq_span,Submodule.span_le]
  rintro _ ⟨u,v,rfl⟩
  let V := C.build S
  let P := (normalizedLine C S).toBlocks
  let F := fun x y => zhuMul V (V.L (-1) x + V.L 0 x) y
  have add (x y z) : F (x+y) z = F x z + F y z := by
    unfold F
    rw [map_add,map_add,add_add_add_comm,zhuMul_add_left]
  change F u v ∈ rawO C
  refine reduce_homogeneous V (P := fun x => F x v ∈ rawO C) ?_ ?_ ?_ u
  · intro p x hx
    by_cases neg : p < 0
    · rw [V.positivity _ neg,Submodule.mem_bot] at hx
      unfold F
      rw [hx,map_zero,map_zero,add_zero,zhuMul_zero_left]
      exact (rawO C).zero_mem
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, p = (r:ℤ) := ⟨p.toNat,by omega⟩
    refine P.total_of_add x (fun y => F y v ∈ rawO C)
      (fun _ _ h t => by rw [add]; exact (rawO C).add_mem h t) (fun i => ?_)
    refine P.total_of_add v (fun y => F (D.proj i x) y ∈ rawO C)
      (fun _ _ h t => by unfold F; rw [zhuMul_add_right]; exact (rawO C).add_mem h t) (fun j => ?_)
    have m : D.proj i x ∈ V.grading r := C.project i _ _ hx
    obtain ⟨a,_,e⟩ := (C.extends_build S).2.2.2.2.2 i j
    change zhuMul V (V.L (-1) (D.proj i x) + V.L 0 (D.proj i x)) (D.proj j v) ∈ rawO C
    rw [zhuMul_L_base V m]
    unfold V
    simp_rw [e _ _ (D.idem i x) (D.idem j v),smul_comm _ a]
    rw [← Finset.smul_sum]
    exact (rawO C).smul_mem _ (Submodule.subset_span ⟨i,j,_,_,r,D.idem i x,D.idem j v,m,rfl⟩)
  · unfold F
    rw [map_zero,map_zero,add_zero,zhuMul_zero_left]
    exact (rawO C).zero_mem
  · intro x y h t
    rw [add]
    exact (rawO C).add_mem h t

theorem raw_iff (vac : C.vac ≠ 0)
    (primary : ∀ x ∈ C.grading 1, mode (D.Y C.ω) 2 x = 0) :
    RawTest C ↔ StronglyRational (C.build S) ∧ Holomorphic (C.build S) := by
  refine ⟨fun t => raw_regular C t vac primary S,fun ⟨sr,hol⟩ => ?_⟩
  unfold RawTest
  rw [rawC2_eq C S,rawO_eq C S]
  exact ⟨sr.c2Cofinite,(dimension_iff (V := C.build S) vac).mp
    (Heat.holomorphic_dimension (C.build S) sr hol)⟩

include S in
theorem raw_window (finite : FiniteDimensional ℂ (A ⧸ rawC2 D)) :
    ∃ b : ℕ, (∀ d : ℤ, b ≤ d → C.grading d ≤ rawC2 D) ∧
      (RawTest C ↔ ∀ d : ℤ, 0 < d → d < b → C.grading d ≤ rawO C) := by
  have cof : C2Cofinite (C.build S) := by
    change FiniteDimensional ℂ (A ⧸ O₂ (C.build S))
    rwa [← rawC2_eq]
  obtain ⟨b,h⟩ := exists_grading_le_O₂ (C.build S) cof
  refine ⟨b,?_,fun t d pos _ => t.2 d pos,fun t => ⟨finite,?_⟩⟩
  · rw [rawC2_eq C S]
    exact h
  · rw [rawO_eq C S] at t ⊢
    exact of_cutoff b h t

#print axioms rawC2_eq
#print axioms rawO_eq
#print axioms raw_iff
#print axioms raw_window
end MonsterRoute.Canonical.ZhuTest
