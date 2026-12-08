import FirstSector

/-! The reflection in the Fricke argument of Paquette, Persson and
Volpato. We use the negative lowering current b = -f. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

structure Roots (W : VertexOperatorAlgebra A) where
  h : A
  k : A
  e : W.grading 1
  b : W.grading 1
  ne : IsLocNilp (W.zeroMode e.val 1)
  nb : IsLocNilp (W.zeroMode b.val 1)
  we : W.zeroMode e.val 1 W.conformalVector = 0
  wb : W.zeroMode b.val 1 W.conformalVector = 0
  eh : W.zeroMode e.val 1 h = (-2:ℂ) • e.val
  bh : W.zeroMode b.val 1 h = (2:ℂ) • b.val
  be : W.zeroMode b.val 1 e.val = h
  ee : W.zeroMode e.val 1 e.val = 0
  bb : W.zeroMode b.val 1 b.val = 0
  ek : W.zeroMode e.val 1 k = 0
  bk : W.zeroMode b.val 1 k = 0

private theorem short (D : End ℂ A) (n : IsLocNilp D) (x : A) (z : D (D x) = 0) :
    expFun n x = x + D x := by
  rw [expFun_eq_expSum n (N := 2) (by simpa [sq] using z)]
  simp [expSum,Finset.sum_range_succ]

namespace Roots
variable (r : Roots W)
def up := inner r.e r.ne r.we
def down := inner r.b r.nb r.wb
def flip : Aut W := r.up * r.down * r.up

theorem flip_h : r.flip r.h = -r.h := by
  have a : r.up r.h = r.h + (-2:ℂ) • r.e.val := by
    change expFun r.ne _ = _
    rw [short _ r.ne _ (by rw [r.eh,map_smul,r.ee,smul_zero]),r.eh]
  have b : r.down r.h = r.h + (2:ℂ) • r.b.val := by
    change expFun r.nb _ = _
    rw [short _ r.nb _ (by rw [r.bh,map_smul,r.bb,smul_zero]),r.bh]
  have c : r.up r.e.val = r.e.val := expFun_of_apply_eq_zero r.ne r.ee
  have d : r.down r.e.val = r.e.val + r.h + r.b.val := by
    change expFun r.nb _ = _
    have z : (W.zeroMode r.b.val 1 ^ 3) r.e.val = 0 := by
      simp only [pow_succ',pow_zero,End.mul_apply,End.one_apply,r.be,r.bh,map_smul,r.bb,smul_zero]
    rw [expFun_eq_expSum r.nb z]
    norm_num [expSum,Finset.sum_range_succ,sq,r.be,r.bh,Nat.factorial]
    module
  change r.up (r.down (r.up r.h)) = _
  rw [a,map_add,map_smul,b,d,show r.h + (2:ℂ) • r.b.val +
    (-2:ℂ) • (r.e.val + r.h + r.b.val) = -r.h + (-2:ℂ) • r.e.val by module,
    map_add,map_neg,map_smul,a,c]
  module

theorem flip_k : r.flip r.k = r.k := by
  have a : r.up r.k = r.k := expFun_of_apply_eq_zero r.ne r.ek
  have b : r.down r.k = r.k := expFun_of_apply_eq_zero r.nb r.bk
  change r.up (r.down (r.up r.k)) = _
  rw [a,b,a]

end Roots
#print axioms Roots.flip_h
#print axioms Roots.flip_k
end MonsterRoute.Reflection
