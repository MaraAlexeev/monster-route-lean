import MirrorProjective
import VOA.Core.QuotientVOA

/-! Simplicity after normalization. Project an ideal to each sector,
as in SeedSimple. Irreducibility of the neutral action and one nonzero
opposite product per sector force a nonzero ideal to hit the vacuum. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Integral
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
    {D : Gluing.Fields G A} (C : Gluing.Conformal D) (S : D.P.Solution)

def IrreduciblePieces (D : Gluing.Fields G A) : Prop :=
  ∀ i (I : Submodule ℂ A),
    (∀ u, D.proj 0 u = u → ∀ k x, x ∈ I → mode (D.Y u) k x ∈ I) →
    (∃ x ∈ I, D.proj i x = x ∧ x ≠ 0) → ∀ y, D.proj i y = y → y ∈ I

def Returns (D : Gluing.Fields G A) : Prop :=
  ∀ i, ∃ u v k, D.proj (-i) u = u ∧ D.proj i v = v ∧ mode (D.Y u) k v ≠ 0

theorem action (a b : G) (u v : A) (hu : D.proj a u = u) (hv : D.proj b v = v) (k) :
    (C.build S).smul u k v = Gluing.scalar (S.c a b) • mode (D.Y u) k v :=
  D.product S a b u v hu hv (-k-1)

theorem inside (a b : G) (u v : A) (hu : D.proj a u = u) (hv : D.proj b v = v) (k) :
    D.proj (a+b) ((C.build S).smul u k v) = (C.build S).smul u k v := by
  rw [action C S a b u v hu hv,map_smul]
  exact congrArg (_ • ·) (D.shifts a b u v hu hv (-k-1))

theorem project (a b u) (hu : D.proj a u = u) (k x) :
    D.proj (a+b) ((C.build S).smul u k x) = (C.build S).smul u k (D.proj b x) := by
  refine (CosetFields.parts D).total_of_add x
    (fun y => D.proj (a+b) ((C.build S).smul u k y) = (C.build S).smul u k (D.proj b y))
    (fun _ _ h t => by rw [PreVertexAlgebra.smul_add_right,map_add,map_add,
      PreVertexAlgebra.smul_add_right,h,t]) (fun j => ?_)
  have e := inside C S a j u _ hu (D.idem j x) k
  by_cases z : b = j
  · subst j
    exact e.trans (congrArg ((C.build S).smul u k) (D.idem b x).symm)
  have t := D.off (a+b) (a+j) (fun h => z (add_left_cancel h))
    ((C.build S).smul u k (D.proj j x))
  rw [e] at t
  change D.proj _ ((C.build S).smul _ _ (D.proj j x)) =
    (C.build S).smul _ _ (D.proj b (D.proj j x))
  rw [D.off _ _ z,PreVertexAlgebra.smul_zero_right,t]

theorem reach (ir : IrreduciblePieces D) (ret : Returns D)
    (I : Submodule ℂ A) (ideal : (C.build S).IsIdeal I) (nz : I ≠ ⊥) :
    C.vac ∈ I.map (D.proj 0) := by
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨i,h⟩ : ∃ i, D.proj i x ≠ 0 := by
    by_contra! z
    exact n ((D.total x).symm.trans (by simp [z]))
  have step (a b u) (hu : D.proj a u = u) (k y) (hy : y ∈ I.map (D.proj b)) :
      (C.build S).smul u k y ∈ I.map (D.proj (a+b)) := by
    obtain ⟨t,mt,rfl⟩ := hy
    exact ⟨_,ideal u t k mt,project C S a b u hu k t⟩
  have full (j) := ir j (I.map (D.proj j)) (by
    intro u hu k y hy
    have e := step 0 j u hu k y hy
    rw [zero_add] at e
    change mode (D.corrected S u) k y ∈ _ at e
    rwa [D.neutral S u hu] at e)
  obtain ⟨u,v,k,hu,hv,nv⟩ := ret i
  have mv := full i ⟨_,⟨x,m,rfl⟩,D.idem i x,h⟩ v hv
  have e := step (-i) i u hu k v mv
  have b := inside C S _ _ _ _ hu hv k
  rw [neg_add_cancel] at e b
  refine full 0 ⟨_,e,b,?_⟩ C.vac C.vac_zero
  rw [action C S _ _ _ _ hu hv]
  exact smul_ne_zero (Gluing.scalar_ne _) nv

theorem simple (ir : IrreduciblePieces D) (ret : Returns D) : (C.build S).IsSimple := by
  classical
  let V := C.build S
  have live : C.vac ≠ 0 := by
    obtain ⟨u,v,k,hu,hv,nv⟩ := ret 0
    intro z
    have e := V.smul_vacuum_neg_one v
    change V.smul v (-1) C.vac = v at e
    rw [z,V.smul_zero_right] at e
    exact nv (by rw [← e,map_zero])
  refine ⟨fun e => live (e.le (show C.vac ∈ (⊤ : Submodule ℂ A) from trivial)),fun I ideal => ?_⟩
  by_cases zero : I = ⊥
  · exact Or.inl zero
  right
  apply InvariantForm.ideal_eq_top_of_vacuum_mem ideal
  by_contra no
  obtain ⟨x,m,e⟩ := reach C S ir ret I ideal zero
  let := DirectSum.IsInternal.chooseDecomposition C.grading C.internal
  let P := ((C.grading 0).subtype.comp (DirectSum.component ℂ ℤ (fun i => C.grading i) 0)).comp
    (DirectSum.decomposeLinearEquiv C.grading).toLinearMap
  have sub : I ≤ LinearMap.ker (P.comp (D.proj 0)) := by
    rw [show I = ⨆ d : ℤ, I ⊓ V.grading d from QuotVOA.isGradedIdeal_of_isIdeal ideal]
    refine iSup_le fun d y hy => ?_
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    by_cases z : d = 0
    · subst d
      obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le hy.2)
      by_cases az : a = 0
      · rw [← eq,az,zero_smul,map_zero,map_zero]
      exact (no ((I.smul_mem_iff az).mp (eq.symm ▸ hy.1))).elim
    exact DirectSum.decompose_of_mem_ne C.grading (C.project 0 d y hy.2) z
  have f := sub m
  rw [LinearMap.mem_ker,LinearMap.comp_apply,e] at f
  exact live ((DirectSum.decompose_of_mem_same C.grading C.vac_mem).symm.trans f)

#print axioms simple
end MonsterRoute.Reflection.Single.Integral
end
