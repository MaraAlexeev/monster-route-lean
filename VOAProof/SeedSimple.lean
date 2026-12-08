import SeedLine
import VOA.Core.QuotientVOA

/-! A final nonzero step back into the neutral row makes the
reconstructed algebra simple. No perfect pairing has to be assumed. -/
noncomputable section
namespace MonsterRoute.Seeds.Cycle
open VOA VOA.VertexOperatorAlgebra Module Fractional.Column
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {N : ℕ} [NeZero N]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}
    (D : Cycle U t vac T N) (C : Stress (insert t U) vac T)

theorem project (f : End ℂ A) (r : ZMod N)
    (h : ∀ i x, D.toBlocks.In i x → D.toBlocks.In (i+r) (f x))
    (i : ZMod N) (x) : D.p (i+r) (f x) = f (D.p i x) := by
  refine D.toBlocks.total_of_add x (fun y => D.p (i+r) (f y) = f (D.p i y))
    (fun _ _ a b => by rw [map_add,map_add,map_add,map_add,a,b]) (fun j => ?_)
  have e := h j _ (D.same j x)
  by_cases z : i = j
  · subst i
    rw [D.same]
    exact e
  have q := D.other (i+r) (j+r) (fun p => z (add_right_cancel p)) (f (D.p j x))
  rw [e] at q
  rw [D.other _ _ z,map_zero,q]

theorem projected_neutral (a) (m : a ∈ U) (i k x) :
    D.p i (mode a k x) = mode a k (D.p i x) := by
  simpa only [add_zero] using D.project (mode a k) 0
    (fun j y h => by rw [add_zero];exact D.neutral a m j y h k) i x

theorem reach (I : Submodule ℂ A) (ideal : (D.algebra C).IsIdeal I) (nz : I ≠ ⊥) :
    vac ∈ I.map (D.p 0) := by
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨i,h⟩ : ∃ i, D.p i x ≠ 0 := by
    by_contra! z
    exact n ((D.total x).symm.trans (by simp [z]))
  refine D.sweep (fun j => I.map (D.p j)) i ⟨_,D.same i x,⟨x,m,rfl⟩,h⟩ ?_ ?_ 0 vac D.unit
  · rintro a ma j k _ _ ⟨y,my,rfl⟩
    have e := ideal (a 0 vac) y k my
    rw [D.action C a (Set.mem_insert_of_mem _ ma)] at e
    exact ⟨_,e,D.projected_neutral a ma j k y⟩
  · rintro j k _ _ ⟨y,my,rfl⟩
    have e := ideal (t 0 vac) y k my
    rw [D.action C t (Set.mem_insert _ _)] at e
    exact ⟨_,e,D.project (mode t k) 1 (fun i x h => D.move i x h k) j y⟩

theorem isSimple (w : C.w ∈ U) : (D.algebra C).IsSimple := by
  classical
  let V := D.algebra C
  refine ⟨fun e => D.live (e.le (show vac ∈ (⊤ : Submodule ℂ A) from trivial)),fun I ideal => ?_⟩
  by_cases zero : I = ⊥
  · exact Or.inl zero
  right
  apply InvariantForm.ideal_eq_top_of_vacuum_mem ideal
  by_contra no
  obtain ⟨x,m,e⟩ := D.reach C I ideal zero
  let := DirectSum.IsInternal.chooseDecomposition C.grade C.internal
  let P := ((C.grade 0).subtype.comp (DirectSum.component ℂ ℤ (fun i => C.grade i) 0)).comp
    (DirectSum.decomposeLinearEquiv C.grade).toLinearMap
  have sub : I ≤ LinearMap.ker (P.comp (D.p 0)) := by
    rw [show I = ⨆ d : ℤ, I ⊓ V.grading d from QuotVOA.isGradedIdeal_of_isIdeal ideal]
    refine iSup_le fun d y hy => ?_
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    by_cases z : d = 0
    · subst d
      obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le hy.2)
      by_cases az : a = 0
      · rw [← eq,az,zero_smul,map_zero,map_zero]
      exact (no ((I.smul_mem_iff az).mp (eq.symm ▸ hy.1))).elim
    have g : D.p 0 y ∈ C.grade d := by
      rw [C.weight,← D.projected_neutral C.w w,(C.weight d y).mp hy.2,map_smul]
    exact DirectSum.decompose_of_mem_ne C.grade g z
  have f := sub m
  rw [LinearMap.mem_ker,LinearMap.comp_apply,e] at f
  have v : vac ∈ C.grade 0 := V.vacuum_mem
  exact D.live ((DirectSum.decompose_of_mem_same C.grade v).symm.trans f)

#print axioms isSimple
end MonsterRoute.Seeds.Cycle
