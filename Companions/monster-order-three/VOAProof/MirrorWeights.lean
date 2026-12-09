import MirrorArrows
import VOA.Modularity.LowestWeightExistence

/-! Spanning homogeneous vectors and separating homogeneous functionals.
Bundle the actual lattice modules with their realized lowest weights. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Channels VOA.Huang.MatrixCoeff
open VOA.Classification.COne VOA.Classification.COne.LatMod
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    (P : LWModule U)

def vectors : Set P.carrier := {x | ∃ a, x ∈ P.isMod.weight a}
def dual : Set (P.carrier →ₗ[ℂ] ℂ) := {f | ∃ a, SupportedAt P.isMod f a}

theorem span : Submodule.span ℂ (vectors P) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← P.isMod.isInternal.submodule_iSup_eq_top]
  exact iSup_le fun a _ h => Submodule.subset_span ⟨a,h⟩

theorem separates : Separates (dual P) := by
  classical
  let d := P.isMod.weight
  let := DirectSum.IsInternal.chooseDecomposition d P.isMod.isInternal
  let c := DirectSum.decomposeLinearEquiv d
  intro x y h
  apply c.injective
  ext a
  let p := (DirectSum.component ℂ ℂ (fun b => d b) a).comp c.toLinearMap
  suffices e : p x = p y from congrArg Subtype.val e
  by_contra ne
  obtain ⟨f,t⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr ne)
  have e := h (f.comp p) ⟨a,by
    intro b n z mz
    have q : p z = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne d mz n)
    rw [LinearMap.comp_apply,q,map_zero]⟩
  change f (p x) = f (p y) at e
  rw [map_sub,e,sub_self] at t
  exact zero_ne_one t

variable (n : ℕ) [NeZero n] (p : ℤ)

def lattice : LWModule (rankOne n) :=
  let T := latticeModule n (NeZero.pos n) p
  let h := OrdVModule.exists_isLowestWeight_of_irreducible T
    (latticeModule_isIrreducible n (NeZero.pos n) p)
  { carrier := Lattice.Lat n
    isMod := T
    h := h.choose
    isLow := h.choose_spec.1
    realized := h.choose_spec.2 }

theorem lattice_simple : (lattice n p).IsIrreducibleLW :=
  latticeModule_isIrreducible n (NeZero.pos n) p

theorem lattice_residue : ∃ k : ℤ, (lattice n p).h = (p:ℂ)^2/(4*n) + k := by
  obtain ⟨w,z,e⟩ := latticeModule_weight_ne_bot n (NeZero.pos n) p (lattice n p).realized
  refine ⟨(w:ℤ) + n*z^2 + p*z,e.trans ?_⟩
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

#print axioms separates
#print axioms lattice_residue
end MonsterRoute.Reflection.Single.Series
end
