import BottomReadings

/-! The normalized trace on the lowest space, evaluated by applying
one mode simultaneously to a basis of that space. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

namespace Sample
variable (s : Sample g N)

local instance finiteGround : FiniteDimensional ℂ (s.twist.weight s.w) := s.twist.finrank _
abbrev Rows := Fin (finrank ℂ (s.twist.weight s.w))
def basis : Basis s.Rows ℂ (s.twist.weight s.w) := Module.finBasis _ _
def column (i : s.Rows) : s.carrier := (s.basis i).val

def diagonal : (s.Rows → s.carrier) →ₗ[ℂ] ℂ :=
  ∑ i, (s.basis.coord i).comp ((internalProjTo s.twist.isInternal s.w).comp (LinearMap.proj i))

theorem diag_apply (f : End ℂ s.carrier) :
    s.diagonal (fun i => f (s.column i)) =
      LinearMap.trace ℂ _ (s.twist.weightBlock f s.w) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace _ s.basis]
  simp only [diagonal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

def size : ℂ := finrank ℂ (s.twist.weight s.w)
theorem size_ne : s.size ≠ 0 := by
  have : Nontrivial (s.twist.weight s.w) := ⟨s.vector,0,s.vector_ne⟩
  unfold size
  exact_mod_cast (finrank_pos (R := ℂ) (M := s.twist.weight s.w)).ne'

theorem diag_self : s.diagonal s.column = s.size := by
  have e : s.twist.weightBlock LinearMap.id s.w = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact internalProjTo_coe s.twist.isInternal _ v
  simpa [e,size] using s.diag_apply LinearMap.id

def groundTrace (d : ℤ) (u : A) : ℂ :=
  LinearMap.trace ℂ _ (s.twist.weightBlock (s.twist.YM u ((d-1)*N)) s.w) / s.size

theorem diag_off (pos : 0 < N) (per : g^N = 1) {d u} (hu : u ∈ V.grading d)
    (k : ℤ) (ne : k ≠ (d-1)*N) :
    s.diagonal (fun i => s.twist.YM u k (s.column i)) = 0 := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have h : s.w + d - k/N - 1 ≠ s.w := by
    intro e
    have t : (k:ℂ)/N = d-1 := by linear_combination -e
    exact ne (by exact_mod_cast (div_eq_iff nz).mp t)
  have e : s.twist.weightBlock (s.twist.YM u k) s.w = 0 := by
    apply LinearMap.ext
    intro v
    change internalProjTo s.twist.isInternal s.w (s.twist.YM u k v.val) = 0
    exact off_projection s.twist (shifts s.twist pos per hu v.property k) h
  rw [diag_apply,e,map_zero]

#print axioms diag_apply
#print axioms diag_off
end Sample
end MonsterRoute.Fractional
