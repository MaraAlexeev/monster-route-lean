import MirrorRoot
import MirrorOscillator
import ChargedEnergy

/-! Recover the current-algebra hypotheses from a rank-one decomposition.
Diagonal charge on the whole extension implies diagonal charge on grade one.
Quietness excludes a null neutral current. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
variable {A C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    {W : VertexOperatorAlgebra A} {U : VertexOperatorAlgebra C}
    {h : W.grading 1}

def gradeOne (W : VertexOperatorAlgebra A) : A →ₗ[ℂ] W.grading 1 :=
  letI := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  (DirectSum.component ℂ ℤ (fun j => W.grading j) 1).comp
    (DirectSum.decomposeLinearEquiv W.grading).toLinearMap

theorem at_one (v : W.grading 1) : gradeOne W v = v := by
  let := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same W.grading v.property

theorem away {d : ℤ} {v} (hv : v ∈ W.grading d) (ne : d ≠ 1) : gradeOne W v = 0 := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne W.grading hv ne

theorem projected (h : W.grading 1) (x : A) :
    gradeOne W (W.zeroMode h.val 1 x) = ⁅h,gradeOne W x⁆ := by
  refine Submodule.iSup_induction W.grading
    (motive := fun v => gradeOne W (W.zeroMode h.val 1 v) = ⁅h,gradeOne W v⁆)
    (show x ∈ ⨆ i, W.grading i by rw [W.isInternal.submodule_iSup_eq_top]; trivial)
    ?_ (by simp) (fun _ _ a b => by rw [map_add,map_add,map_add,a,b,lie_add])
  intro d v hv
  have m := W.zeroMode_mem_grading h.property hv
  by_cases eq : d = 1
  · subst d
    exact (at_one (W := W) ⟨_,m⟩).trans
      (congrArg (fun z => ⁅h,z⁆) (at_one (W := W) ⟨v,hv⟩)).symm
  rw [away m eq,away hv eq,lie_zero]

theorem spans {V : ℤ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    {n : ℕ} [NeZero n] {t : ℤ} (D : StripModel V n t (fun k => mode (W.Y h.val) k)) :
    Submodule.span ℂ {x | Charged h 0 x} = ⊤ := by
  let S := Submodule.span ℂ {x | Charged h 0 x}
  apply top_unique
  intro v _
  rw [← at_one v]
  refine D.by_charge (fun x => gradeOne W x ∈ S) (by rw [map_zero];exact S.zero_mem)
    (fun _ _ a b => by rw [map_add];exact S.add_mem a b) ?_ _
  intro x c eq
  refine Submodule.subset_span ⟨⟨c,?_⟩,⟨0,by simp⟩⟩
  change W.zeroMode h.val 1 x = _ at eq
  rw [← projected,eq,map_smul]

theorem norm_nonzero (D : Core h 0 U) (quiet : U.grading 1 = ⊥)
    (e : W.grading 1) (ne : e ≠ 0) (he : ⁅h,e⁆ = (2:ℂ) • e) :
    W.smul h 1 h ≠ 0 := by
  intro zero
  have z : h = 0 := by
    apply D.no_current quiet
    intro i hi
    simp only [ite_self,zero_smul]
    refine ⟨?_,W.smul_zero_left _ _⟩
    rcases eq_or_ne i 0 with rfl|nz
    · exact congrArg Subtype.val (lie_self h)
    rcases eq_or_ne i 1 with rfl|nt
    · exact zero
    have s := W.smul_mem_grading h.property h.property i
    rwa [W.positivity (1+1-i-1) (by omega),Submodule.mem_bot] at s
  rw [z,zero_lie] at he
  exact smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) ne he.symm

#print axioms spans
#print axioms norm_nonzero
end MonsterRoute.Reflection.Single
end
