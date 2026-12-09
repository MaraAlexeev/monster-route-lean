import RowCommutant
import FusionLines
import FusionDetect

/-! Give the single-row calculation the actual pinned representation.
Only the vacuum is marked on this family. The upstream input remembers
that the vacuum partner contains the original lowest weight. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three Matrix Finset VOA.Huang.VerlindeFusion
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {J : Type} [Fintype J] [DecidableEq J] [Zero J] {L : J → LWModule U}
    {a : ArrayData L} {D : ModularData U J}

def RowHuang (U : VertexOperatorAlgebra A) (J : Type) [Fintype J] [DecidableEq J] [Zero J] : Prop :=
  ∀ D : ModularData U J, VOA.Classification.COne.Nice U →
    ZhuModularityAnalytic D → Irredundant D.Mfam → VOA.Complete D.Mfam →
    Nonempty (ModuleEquiv U (D.Mfam 0).isMod (adjointModule U)) →
    (∀ i j, famFusion D i 0 j = if j = i then 1 else 0) ∧
    (∃ σ : J → J, (∀ i j, famFusion D i j 0 = if j = σ i then 1 else 0) ∧
      ∀ i, (D.Mfam (σ i)).isMod.weight (D.h i) ≠ ⊥) ∧
    (∀ i z, ∃ μ : ℂ, ∀ x, ∑ y, (famFusion D i x y : ℂ) * D.repS y z = μ * D.repS x z)

theorem integral_shift (U : VertexOperatorAlgebra A) (w : ℂ) (n : ℕ) :
    modularTEntry U (w+n) = modularTEntry U w := by
  rw [modularTEntry,modularTEntry,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n,?_⟩
  push_cast
  ring

theorem RowHuang.huang {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I]
    (arg : RowHuang U I) : HuangAt U I := by
  intro M nice law irr full vac
  obtain ⟨unit,⟨σ,opp,_⟩,eig⟩ := arg M nice law irr full vac
  exact ⟨unit,⟨σ,opp⟩,eig⟩

theorem Pinned.rows (q : Pinned a D) (input : RowHuang U J)
    (sr : StronglyRational U) (pos : Positive L) :
    ∃ F : RowData J, F.n = fusion L ∧ F.S = D.rep ModularGroup.S ∧
      F.T = fun x => modularTEntry U (L x).h := by
  have irr : Irredundant D.Mfam := by rw [q.fam]; exact a.faithful
  have full : VOA.Complete D.Mfam := by rw [q.fam]; exact a.complete
  have vac : Nonempty (ModuleEquiv U (D.Mfam 0).isMod (adjointModule U)) := by
    rw [q.fam]
    exact a.vacuum sr pos
  obtain ⟨unit,⟨σ,dual,live⟩,eig⟩ := input D (a.nice sr pos) q.law irr full vac
  choose d hd using eig
  let t := fun x => modularTEntry U (D.h x)
  have nz (x : J) : t x ≠ 0 := Complex.exp_ne_zero _
  have tr : D.rep ModularGroup.T = diagonal t := by
    rw [D.rep_T]
    rfl
  have inv : diagonal t * diagonal (fun x => (t x)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext x
    exact mul_inv_cancel₀ (nz x)
  have e : famFusion D = fusion L := by
    funext i j k
    unfold famFusion
    rw [q.fam]
    rfl
  refine ⟨{ n := famFusion D
            dual := σ
            unit := unit
            vac := dual
            S := D.rep ModularGroup.S
            R := D.rep (ModularGroup.S⁻¹)
            right := by rw [← map_mul,mul_inv_cancel,map_one]
            left := by rw [← map_mul,inv_mul_cancel,map_one]
            d := d
            eigen := ?_
            T := t
            nz := nz
            same := ?_
            word := ?_ },e,rfl,?_⟩
  · intro i
    ext x y
    rw [D.rep_S,Matrix.mul_apply,Matrix.mul_diagonal,mul_comm _ (d i y)]
    exact hd i y x
  · intro i
    obtain ⟨k,h⟩ := (D.hasWeight (σ i)).2 _ (live i)
    exact (congrArg (modularTEntry U) h |>.trans (integral_shift U _ k)).symm
  · have h := congrArg D.rep modular_word
    simp only [map_mul,tr] at h
    conv_rhs => rw [← h,mul_assoc _ (diagonal t),inv,mul_one]
  · change (fun x => modularTEntry U (D.h x)) = _
    rw [q.low]

#print axioms RowHuang.huang
#print axioms Pinned.rows
end MonsterRoute.Fusion
