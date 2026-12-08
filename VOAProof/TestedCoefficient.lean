import ReadAll
import VerticalSeries

/-! Test the explicit finite expression, summing first over the
descendants of the test vector. This is the order in which the two
skew maps and the contragredient adjoint read the same coefficient. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


theorem tested_coefficient (F : InvariantForm V) (T : Tensor s B) (k : ℤ) (M N d : ℕ)
    (y : B) (x : s.carrier) (v : A) :
    F.form (coefficient W s T k M N d y x) v =
      ∑ l ∈ range (d+1), ((l.factorial:ℂ)⁻¹) •
        ∑ t ∈ range N, coeff t • ∑ j ∈ range M, coeff j •
          F.form (T (k+((d:ℤ)-l-t)*n+j*n) ((d:ℤ)-l)
            ((W.L 1^j) y) ((lower s^t) x)) ((V.L 1^l) v) := by
  rw [at_origin]
  simp only [both,apply_fold,packet,translatedSeries,divided,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,move_right,smul_eq_mul,Finset.mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j _
  rw [show k+((j:ℤ)-t)*n+((d:ℤ)-l)*n = k+((d:ℤ)-l-t)*n+j*n by ring]
  ring

#print axioms tested_coefficient
end MonsterRoute.PowerSectors.Desc
end
