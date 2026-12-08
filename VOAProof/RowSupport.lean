import FiniteRows
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Translation differentiates the left input. On sequences this
amounts to multiplication by the output weight, up to a constant.
Each surviving weight therefore gives a distinct dual eigenvalue. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

local notation "D" => V.toPreVertexAlgebra.T

def countWeight (g : Aut V) : End ℂ (Seq g) where
  toFun f n := (n : ℂ) • f n
  map_add' := by intros; funext n; simp [smul_add]
  map_smul' := by intros; funext n; simp only [Pi.smul_apply,RingHom.id_apply]; apply smul_comm

theorem count_row (g : Aut V) (p q : ℤ) (x y : A) :
    countWeight g (row g p q x y) =
      row g (p+1) q (D x) y + ((p+q:ℤ):ℂ) • row g p q x y := by
  funext n
  change (n : ℂ) • row g p q x y n = _
  simp only [Pi.add_apply,Pi.smul_apply,row]
  rw [show p+1+q-n-1 = p+q-n by omega,V.smul_T_apply,← Int.cast_smul_eq_zsmul ℂ,
    map_smul,← add_smul]
  congr 1
  push_cast
  ring

theorem invariant (g : Aut V) : ∀ f ∈ rows g, countWeight g f ∈ rows g := by
  change rows g ≤ (rows g).comap (countWeight g)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,q,x,y,hx,hy,ox,oy,rfl⟩
  change countWeight g (row g p q x y) ∈ rows g
  rw [count_row]
  exact (rows g).add_mem (Submodule.subset_span ⟨p+1,q,D x,y,V.T_mem_grading hx,hy,
    by rw [aut_D,ox,map_neg],oy,rfl⟩) ((rows g).smul_mem _ (Submodule.subset_span
      ⟨p,q,x,y,hx,hy,ox,oy,rfl⟩))

theorem row_bound_of_control (P : Control g) (finite : C2Cofinite V) :
    ∃ N : ℤ, ∀ n > N, ∀ f ∈ rows g, f n = 0 := by
  have := finite_rows_of_control P finite
  let T := (countWeight g).restrict (invariant g)
  have fin := (End.finite_hasEigenvalue T.dualMap).preimage
    (Set.injOn_of_injective (Int.cast_injective (α := ℂ)))
  obtain ⟨N,hN⟩ := fin.bddAbove
  refine ⟨N,fun n big f hf => ?_⟩
  by_contra bad
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ bad
  let e : Module.Dual ℂ (rows g) :=
    l ∘ₗ (LinearMap.proj n) ∘ₗ (rows g).subtype
  apply (not_le_of_gt big)
  apply hN
  apply End.hasEigenvalue_of_hasEigenvector (x := e)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
  · ext u
    exact map_smul l (n : ℂ) (u.val n)
  · intro z
    have t := LinearMap.congr_fun z ⟨f,hf⟩
    change l (f n) = 0 at t
    exact one_ne_zero (hl.symm.trans t)

theorem row_bound (P : Pair g) (finite : C2Cofinite V) :
    ∃ N : ℤ, ∀ n > N, ∀ f ∈ rows g, f n = 0 :=
  row_bound_of_control P.controls finite

#print axioms row_bound
end MonsterRoute.Parity
