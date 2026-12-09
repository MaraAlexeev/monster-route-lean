import PrimeOrdinary
import VOA.Huang.BuhlSpanningMain

/-! An arbitrary simple realization of a box over a strongly finite
base is already strongly finite. No regularity assumption on the
extension is needed. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Module Products Products.Clifford
open VOA.Huang.FusionC2 VOA.Huang.BuhlSpanning
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}
    {S : AddSubgroup (Label n)}

namespace Copy
variable (A : Copy U X L S)

theorem vir (i k x) : A.gr.p i (X.V.L k x) = X.V.L k (A.gr.p i x) := by
  change A.gr.p i (X.V.smul X.V.conformalVector (k+1) x) =
    X.V.smul X.V.conformalVector (k+1) (A.gr.p i x)
  simp only [← A.right,← A.j.conformal,A.read,A.act]

include A in
theorem self_dual (su : StronglyFinite U.V) (simple : X.V.IsSimple) : X.V.SelfDual := by
  apply (VertexOperatorAlgebra.selfDual_iff simple).mpr
  intro x hx
  obtain ⟨u,h⟩ := (A.base _).mp (A.gr.same 0 x)
  have m : u ∈ U.V.grading 1 := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
    apply A.j.inj
    rw [A.j.hom.map_L A.j.conformal,map_smul,h,← A.vir,X.V.L_zero_grading _ hx,map_smul]
  have low : X.V.L 1 x ∈ X.V.grading 0 := X.V.smul_mem_grading X.V.conformal_mem hx 2
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (X.V.vacuum_grade.le low)
  have fixed : A.gr.p 0 (X.V.L 1 x) = X.V.L 1 x := by
    rw [← e,map_smul,A.gr.unit]
  rw [← fixed,A.vir,← h,← A.j.hom.map_L A.j.conformal,
    (VertexOperatorAlgebra.selfDual_iff su.simple).mp su.selfDual u m,map_zero]

include A in
theorem finite (cu : C2Cofinite U.V) (ir : ∀ x, (L x).isMod.IsIrreducible) :
    C2Cofinite X.V := by
  let q := mk₂ X.V
  let f (i : S) := q.comp (A.put i)
  have piece (i) : FiniteDimensional ℂ (LinearMap.range (f i)) := by
    let N := C2M (L i.val).isMod.toWeakModule
    let _ : FiniteDimensional ℂ ((L i.val).carrier ⧸ N) :=
      moduleC2Cofinite_of_irreducibleLW cu (L i.val) (ir _)
    have le : N ≤ LinearMap.ker (f i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,b,rfl⟩
      apply (mk₂_eq_zero_iff X.V).mpr
      change A.put i (mode ((L i.val).isMod.YM a) (-2) b) ∈ O₂ X.V
      rw [A.act]
      exact Submodule.subset_span ⟨_,_,rfl⟩
    have eq : LinearMap.range (N.liftQ (f i) le) = LinearMap.range (f i) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨v,rfl⟩ := N.mkQ_surjective x
        exact ⟨v,rfl⟩
      · exact fun ⟨v,e⟩ => ⟨N.mkQ v,e⟩
    rw [← eq]
    infer_instance
  let _ := piece
  let T := ⨆ i, LinearMap.range (f i)
  apply Module.Finite.of_surjective T.subtype
  intro y
  obtain ⟨x,rfl⟩ := mk₂_surjective X.V y
  refine ⟨⟨q x,?_⟩,rfl⟩
  rw [← A.gr.total x,map_sum]
  exact T.sum_mem fun i _ => (le_iSup (fun j => LinearMap.range (f j)) i)
    ⟨A.get i x,congrArg q (A.right i x)⟩

theorem put_range (i : S) (x) : x ∈ LinearMap.range (A.put i) ↔ A.gr.toBlocks.In i x :=
  ⟨fun ⟨_,e⟩ => e ▸ A.into _ _,fun h => ⟨A.get i x,(A.right i x).trans h⟩⟩

def graded (simple : X.V.IsSimple) : Graded A.j S where
  part i := LinearMap.range (A.put i)
  total := by
    apply top_unique
    intro x _
    rw [← A.gr.total x]
    exact Submodule.sum_mem _ fun i _ => (le_iSup (fun j => LinearMap.range (A.put j)) i)
      ⟨_,A.right i x⟩
  base := Submodule.ext fun x => (A.put_range 0 x).trans (A.base x)
  mul := fun i j _ a _ b k => (A.put_range _ _).mpr
    (A.gr.product ((A.put_range i _).mp a) ((A.put_range j _).mp b) k)
  opposite := by
    let id : Inclusion X.V X.V := ⟨LinearMap.id,Function.injective_id,⟨rfl,fun _ _ _ => rfl⟩,rfl⟩
    let K := A.gr.restrict ⊤ id A.j simple A.base (fun x =>
      ⟨fun _ i h => (h trivial).elim,fun _ => ⟨x,rfl⟩⟩)
    intro i T h
    apply K.opposite ⟨i,trivial⟩
    exact fun u a v b k => h u ((A.put_range _ _).mpr ((A.gr.in_range _ _).mp a))
      v ((A.put_range _ _).mpr ((A.gr.in_range _ _).mp b)) k

def models (simple : X.V.IsSimple) : (A.graded simple).Models (fun i : S => L i.val) where
  put := A.put
  range _ := rfl
  act := A.act

end Copy
#print axioms Copy.self_dual
#print axioms Copy.finite
#print axioms Copy.models
end MonsterRoute.Canonical.Subdivision
