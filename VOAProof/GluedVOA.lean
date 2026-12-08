import GluedGrading
import GluedLocality

/-! Construct a LeanVOA vertex operator algebra by scalar normalization.
The vacuum sector acts exactly as before, including its stress tensor.
The theorem assumes integral projective fields with the stated exchange
law. It does not manufacture intertwining operators from fusion rules. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module
set_option maxHeartbeats 800000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]

namespace Conformal
variable {D : Fields G A} (C : Conformal D) (S : D.P.Solution)

theorem creation (x : A) :
    mode (D.corrected S x) (-1) C.vac = x ∧
    ∀ n : ℤ, 0 ≤ n → mode (D.corrected S x) n C.vac = 0 := by
  have eq (m : ℤ) : D.corrected S x m C.vac = D.Y x m C.vac := by
    change (∑ i, D.Y (D.proj i x) m * D.diag S i) C.vac = _
    rw [LinearMap.sum_apply]
    simp only [End.mul_apply, D.diag_on S _ 0 _ C.vac_zero,S.last,scalar_zero,one_smul]
    let f : A →ₗ[ℂ] A :=
      { toFun := fun y => D.Y y m C.vac
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun a b => by rw [map_smul]; rfl }
    change ∑ i, f (D.proj i x) = f x
    rw [← map_sum,D.total]
  simpa only [mode,eq] using (show mode (D.Y x) (-1) C.vac = x ∧
    ∀ n : ℤ, 0 ≤ n → mode (D.Y x) n C.vac = 0 from C.create x)

theorem translation (x : A) :
    D.corrected S (mode (D.corrected S C.ω) 0 x) = deriv (D.corrected S x) := by
  rw [D.neutral S _ C.stress_zero]
  have one (i y) (hy : D.proj i y = y) :
      D.corrected S (mode (D.Y C.ω) 0 y) = deriv (D.corrected S y) := by
    have same : D.proj i (mode (D.Y C.ω) 0 y) = mode (D.Y C.ω) 0 y := by
      simpa only [zero_add,mode] using D.shifts 0 i _ _ C.stress_zero hy (-0-1)
    apply FormalDist.ext
    intro m
    rw [D.on_piece S i _ same,C.translate,deriv_apply,deriv_apply,D.on_piece S i _ hy,
      smul_mul_assoc]
  rw [← D.total x,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => one i _ (D.idem i x)

def build : VertexOperatorAlgebra A where
  grading := C.grading
  isInternal := C.internal
  finrank := C.finite
  Y := D.corrected S
  vacuum := C.vac
  vacuum_mem := C.vac_mem
  grading_mode := C.graded S
  vacuum_Y := (D.neutral S _ C.vac_zero).trans C.unit
  creation := C.creation S
  locality := D.locality S
  regularity := C.truncated S
  conformalVector := C.ω
  conformal_mem := C.stress_mem
  centralCharge := C.charge
  virasoro := by rw [D.neutral S _ C.stress_zero]; exact C.vir
  L0_grading := by rw [D.neutral S _ C.stress_zero]; exact C.energy
  translation := C.translation S
  vacuum_grade := C.vac_grade
  positivity := C.positive

def Extends (V : VertexOperatorAlgebra A) : Prop :=
  V.grading = C.grading ∧ V.vacuum = C.vac ∧ V.conformalVector = C.ω ∧
  V.centralCharge = C.charge ∧
  (∀ x, D.proj 0 x = x → V.Y x = D.Y x) ∧
  ∀ i j, ∃ a : ℂ, a ≠ 0 ∧ ∀ x y, D.proj i x = x → D.proj j y = y →
    ∀ m, V.smul x m y = a • mode (D.Y x) m y

theorem extends_build : C.Extends (C.build S) :=
  ⟨rfl,rfl,rfl,rfl,D.neutral S,fun i j =>
    ⟨_,scalar_ne (S.c i j),fun x y hx hy m => D.product S i j x y hx hy (-m-1)⟩⟩

theorem exists_extension {π : Grid →+ G} (L : Periods π) (iso : ∀ x, D.P.O x x = 0) :
    ∃ V, C.Extends V := by
  obtain ⟨s⟩ := D.P.normalize L iso
  exact ⟨_,C.extends_build s⟩

end Conformal

theorem circle_extension {n : ℕ} [Fintype (Reflection.glue n)] (hn : 1 < n)
    {D : Fields (Reflection.glue n) A} (C : Conformal D) (iso : ∀ x, D.P.O x x = 0) :
    ∃ V, C.Extends V := C.exists_extension (gluePeriods hn) iso

theorem cyclic_extension {n : ℕ} [Fintype (ZMod n)] (hn : 0 < n)
    {D : Fields (ZMod n) A} (C : Conformal D) (iso : ∀ x, D.P.O x x = 0) :
    ∃ V, C.Extends V := C.exists_extension (cyclePeriods hn) iso

#print axioms Conformal.build
#print axioms circle_extension
#print axioms cyclic_extension
#check circle_extension
end MonsterRoute.Gluing
