import LineClifford
import OneIntertwiner

/-! Coarsen a finite grading by any cyclic character. The resulting
symmetry has the required order, and its fixed algebra is exactly the
sum on the kernel. No coprimality among the original factors is needed. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional Fractional.Column Module
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {A G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup G] [Fintype G]
    {V : VertexOperatorAlgebra A} {p : ℕ} [NeZero p]

structure Grading (V : VertexOperatorAlgebra A) (G : Type) [AddCommGroup G] [Fintype G]
    extends Blocks G A where
  unit : toBlocks.In 0 V.vacuum
  stress : toBlocks.In 0 V.conformalVector
  product : ∀ {i j x y}, toBlocks.In i x → toBlocks.In j y → ∀ k, toBlocks.In (i+j) (V.smul x k y)
  live : ∀ i, ∃ x, toBlocks.In i x ∧ x ≠ 0

namespace Grading
variable (P : Grading V G) (w : G →+ ZMod p)

def gather (a : ZMod p) : End ℂ A := ∑ i, if w i = a then P.p i else 0

omit [NeZero p] in
theorem read (i a x) : P.p i (P.gather w a x) = if w i = a then P.p i x else 0 := by
  rw [gather,LinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
  · split <;> simp [P.same]
  · intro j _ ne
    split <;> simp [P.other _ _ ne.symm]
  · simp

theorem ext {x y : A} (h : ∀ i, P.p i x = P.p i y) : x = y := by
  rw [← P.total x,← P.total y]
  exact Finset.sum_congr rfl (fun i _ => h i)

def coarse : Blocks (ZMod p) A where
  p := P.gather w
  total := fun x => P.ext fun i => by simp [map_sum,P.read]
  same := fun a x => P.ext fun i => by
    rw [P.read,P.read]
    split <;> simp_all
  other := fun a b ne x => P.ext fun i => by
    rw [P.read,P.read,map_zero]
    split <;> simp_all

theorem inside {i x} (h : P.toBlocks.In i x) : (P.coarse w).In (w i) x := by
  change P.gather w (w i) x = x
  apply P.ext
  intro j
  rw [P.read]
  split
  · rfl
  · rename_i ne
    have d : j ≠ i := fun e => ne (congrArg w e)
    exact (h ▸ P.other j i d x).symm

theorem outside {a x} (h : (P.coarse w).In a x) (i) (ne : w i ≠ a) : P.p i x = 0 := by
  change P.gather w a x = x at h
  exact (congrArg (P.p i) h).symm.trans ((P.read w i a x).trans (by simp [ne]))

theorem iff_inside {a x} : (P.coarse w).In a x ↔ ∀ i, w i ≠ a → P.p i x = 0 := by
  refine ⟨fun h => P.outside w h,fun h => ?_⟩
  change P.gather w a x = x
  apply P.ext
  intro i
  rw [P.read]
  split
  · rfl
  · exact (h i ‹_›).symm

def line : Line V p where
  toBlocks := P.coarse w
  unit := by simpa using P.inside w P.unit
  stress := by simpa using P.inside w P.stress
  product := by
    intro a b x y hx hy k
    apply (P.iff_inside w).mpr
    intro l ne
    refine P.toBlocks.total_of_add x (fun u => P.p l (V.smul u k y) = 0)
      (fun _ _ r s => by rw [V.smul_add_left,map_add,r,s,add_zero]) (fun i => ?_)
    refine P.toBlocks.total_of_add y (fun v => P.p l (V.smul (P.p i x) k v) = 0)
      (fun _ _ r s => by rw [V.smul_add_right,map_add,r,s,add_zero]) (fun j => ?_)
    by_cases hi : w i = a
    · by_cases hj : w j = b
      · have d : l ≠ i+j := fun e => ne (by rw [e,map_add,hi,hj])
        have t := P.other l (i+j) d (V.smul (P.p i x) k (P.p j y))
        rw [P.product (P.same i x) (P.same j y) k] at t
        exact t
      · rw [P.outside w hy j hj,V.smul_zero_right,map_zero]
    · rw [P.outside w hx i hi,V.smul_zero_left,map_zero]

def turn : Aut V := (P.line w).turn (primitive (NeZero.pos p))

theorem period : P.turn w ^ p = 1 := (P.line w).period _

theorem order (hp : 1 < p) (sur : Function.Surjective w) : orderOf (P.turn w) = p := by
  obtain ⟨i,hi⟩ := sur 1
  obtain ⟨x,h,nx⟩ := P.live i
  exact (P.line w).exact_order _ hp ⟨x,hi ▸ P.inside w h,nx⟩

theorem fixed_iff (x) : P.turn w x = x ↔ ∀ i, w i ≠ 0 → P.p i x = 0 :=
  ((P.line w).fixed _ x).trans (P.iff_inside w)

theorem eigen_iff (a : ZMod p) (x) :
    x ∈ part (P.turn w) (Fractional.root p ^ a.val) ↔ ∀ i, w i ≠ a → P.p i x = 0 :=
  ((P.line w).phase_iff _ a x).trans (P.iff_inside w)

theorem single (inj : Function.Injective w) (i x) :
    x ∈ part (P.turn w) (Fractional.root p ^ (w i).val) ↔ P.toBlocks.In i x := by
  rw [P.eigen_iff]
  constructor
  · intro h
    change P.p i x = x
    conv_rhs => rw [← P.total x]
    rw [Finset.sum_eq_single i]
    · exact fun j _ ne => h j (fun e => ne (inj e))
    · simp
  · exact fun h => (P.iff_inside w).mp (P.inside w h)

#print axioms order
#print axioms fixed_iff
#print axioms eigen_iff
#print axioms single
end Grading
end MonsterRoute.Canonical.Subdivision
