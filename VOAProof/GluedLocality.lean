import ProjectiveFields

/-! A single scalar correction kills the exchange factor simultaneously
on every third sector. This gives ordinary locality of the corrected fields. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module
set_option maxHeartbeats 800000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]

private theorem eval_pow (f : FormalDist₂ (End ℂ A)) (d : FormalDist₂ A)
    (z : A) (a : ℂ) (h : ∀ m n, f m n z = a • d m n) (N : ℕ) (m n : ℤ) :
    mulBySubPow N f m n z = a • mulBySubPow N d m n := by
  induction N generalizing m n with
  | zero => exact h m n
  | succ N ih =>
    rw [mulBySubPow_succ,mulBySubPow_succ,LinearMap.comp_apply,LinearMap.comp_apply,
      mulBySub_apply,mulBySub_apply,LinearMap.sub_apply,ih,ih,smul_sub]

namespace Fields
variable (D : Fields G A) (S : D.P.Solution)

theorem local_pieces (i j : G) (x y : A) (hx : D.proj i x = x) (hy : D.proj j y = y) :
    Local (D.corrected S x) (D.corrected S y) := by
  obtain ⟨N,h⟩ := D.braided i j x y hx hy
  refine ⟨N,FormalDist₂.ext (fun m n => LinearMap.ext (fun z => ?_))⟩
  change mulBySubPow N (bracketDist (D.corrected S x) (D.corrected S y)) m n z = 0
  nth_rw 1 [← D.total z]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  let t := D.proj k z
  have ht : D.proj k t = t := D.idem k z
  let a := scalar (S.c j k) * scalar (S.c i (j+k))
  have eq (p q : ℤ) : bracketDist (D.corrected S x) (D.corrected S y) p q t =
      a • defect D.Y (scalar (exchange D.P i j k)) x y t p q := by
    rw [bracketDist_apply,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
      D.product S j k y t hy ht,D.product S i k x t hx ht,map_smul,map_smul,
      D.product S i (j+k) x _ hx (D.shifts j k y t hy ht q),
      D.product S j (i+k) y _ hy (D.shifts i k x t hx ht p)]
    dsimp only [defect,a]
    rw [smul_sub,smul_smul,smul_smul,smul_smul,cancel_exchange]
  exact (eval_pow _ _ _ _ eq N m n).trans (by rw [h k t ht]; exact smul_zero _)

theorem locality (x y : A) : Local (D.corrected S x) (D.corrected S y) := by
  have ex (z) : D.corrected S z = ∑ i, D.corrected S (D.proj i z) := by
    rw [← map_sum,D.total]
  rw [ex x,ex y]
  apply VertexOperatorAlgebra.Local.sum
  intro i _
  apply Local.symm
  apply VertexOperatorAlgebra.Local.sum
  intro j _
  exact D.local_pieces S j i _ _ (D.idem j y) (D.idem i x)

end Fields
#print axioms Fields.locality
end MonsterRoute.Gluing
