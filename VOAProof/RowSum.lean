import VOA.Huang.FusionTop

/-! Finite sums of ordinary rows. The weight decomposition and
its lower bound are computed on the summands. -/
noncomputable section
namespace MonsterRoute.RowSum
open VOA Module
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {G : Type} [Fintype G] (M : G → LWModule W)

abbrev Space := ∀ i, (M i).carrier

def get (i : G) : Space M →ₗ[ℂ] (M i).carrier := LinearMap.proj i
def put (i : G) : (M i).carrier →ₗ[ℂ] Space M := by classical exact LinearMap.single ℂ (fun j => (M j).carrier) i

omit [Fintype G] in
@[simp] theorem same (i : G) (x : (M i).carrier) : put M i x i = x := by
  classical
  change (Pi.single i x : Space M) i = x
  rw [Pi.single_eq_same]

omit [Fintype G] in
theorem off {i j : G} (n : j ≠ i) (x : (M i).carrier) : put M i x j = 0 := by
  classical
  change (Pi.single i x : Space M) j = 0
  rw [Pi.single_eq_of_ne n]

theorem total (x : Space M) : ∑ i, put M i (x i) = x := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j,same]
  · exact fun i _ n => off M n.symm _
  · simp

def energy : End ℂ (Space M) :=
  LinearMap.pi fun i => (mode ((M i).isMod.YM W.conformalVector) 1).comp (get M i)

def weight (a : ℂ) : Submodule ℂ (Space M) where
  carrier := {x | ∀ i, x i ∈ (M i).isMod.weight a}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hx hy i => add_mem (hx i) (hy i)
  smul_mem' := fun c _ hx i => Submodule.smul_mem _ c (hx i)

omit [Fintype G] in
theorem put_weight (i : G) {x : (M i).carrier} {a : ℂ} (h : x ∈ (M i).isMod.weight a) :
    put M i x ∈ weight M a := by
  intro j
  by_cases e : j = i
  · subst j
    rwa [same]
  rw [off M e]
  exact zero_mem _

omit [Fintype G] in
theorem eigen (a : ℂ) (x : Space M) : x ∈ weight M a ↔ energy M x = a • x := by
  constructor
  · exact fun h => funext fun i => (M i).isMod.L0_weight a _ (h i)
  exact fun h i => eigenvector_mem_weight _ (congrFun h i)

theorem internal : DirectSum.IsInternal (weight M) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(energy M).eigenspaces_iSupIndep.mono (fun a x h => ?_),eq_top_iff.mpr ?_⟩
  · exact Module.End.mem_eigenspace_iff.mpr ((eigen M a x).mp h)
  intro x _
  rw [← total M x]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have h : x i ∈ ⨆ a, (M i).isMod.weight a := by
    rw [(M i).isMod.isInternal.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction _ (motive:=fun y => put M i y ∈ ⨆ a, weight M a)
    h (fun a y t => (le_iSup (weight M) a) (put_weight M i t)) ?_ ?_
  · rw [map_zero];exact zero_mem _
  · intro x y r s
    rw [map_add]
    exact add_mem r s

theorem finite (a : ℂ) : FiniteDimensional ℂ (weight M a) := by
  let : ∀ i, FiniteDimensional ℂ ((M i).isMod.weight a) := fun i => (M i).isMod.finrank a
  let f : weight M a →ₗ[ℂ] (∀ i, (M i).isMod.weight a) :=
    LinearMap.pi fun i => ((get M i).comp (weight M a).subtype).codRestrict _ (fun x => x.property i)
  exact Module.Finite.of_injective f (fun x y h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

theorem lower : ∃ b : ℝ, ∀ a, weight M a ≠ ⊥ → b ≤ a.re := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun i => (M i).h.re)).bddBelow
  refine ⟨b,fun a ne => ?_⟩
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i,u⟩ : ∃ i, x i ≠ 0 := by
    by_contra! e
    exact nx (funext e)
  obtain ⟨k,rfl⟩ := (M i).isLow a (fun z => u (by
    have := hx i
    rwa [z,Submodule.mem_bot] at this))
  exact (h ⟨i,rfl⟩).trans (by simp)

#print axioms internal
#print axioms finite
#print axioms lower
end MonsterRoute.RowSum
