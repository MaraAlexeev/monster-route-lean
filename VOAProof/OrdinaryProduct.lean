import OrdinaryEigen

/-! A lift of the ordinary, ungraded VOA multiplication determines the
categorical product on every group of eigenspaces. The opposite maps
are epimorphisms because their actual coefficients span the vacuum. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Products Fractional
universe v u
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V} {z : Aut H}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    (F : Image W C) (I : FixedCopy W z) {N : ℕ} [NeZero N]

/-- A categorical product on the whole extension, with exactly the
ordinary coefficients and no logarithms or nonintegral modes. -/
structure Lift where
  alg : ProductObject (F.obj (whole I))
  unit : alg.one = F.unit.hom ≫ F.send (inclusion I)
  at_int : ∀ (k : ℤ) x y, F.coefficient alg.mul k 0 x y = H.smul x k y
  zero : ∀ (n : ℂ) l, (∀ k : ℤ, n ≠ k ∨ l ≠ 0) → ∀ x y, F.coefficient alg.mul n l x y = 0

namespace Lift
variable {F I} (L : Lift F I) (per : z^N=1)

def pieces : Pieces L.alg (ZMod N) where
  obj i := F.obj (piece I i)
  put i := F.send (put I i)
  get i := F.send (get I per i)
  same i := by
    rw [← F.comp,show (put I i).thenMap (get I per i) = ident _ from Map.ext (same I per i),F.id]
  unit := F.unit ≪≫ F.iso (base I N) (retract I per) (left I per) (right I per)
  base := by
    change (F.unit.hom ≫ F.send (base I N)) ≫ F.send (put I 0) = L.alg.one
    rw [Category.assoc,← F.comp,L.unit,
      show (base I N).thenMap (put I 0) = inclusion I from Map.ext (fun _ => rfl)]
  closed := by
    intro i j k p
    apply F.faithful
    intro n l x y
    rw [F.inputs,F.inputs,← Category.assoc,F.output,F.output]
    by_cases e : ∃ d : ℤ, n=d ∧ l=0
    · obtain ⟨d,rfl,rfl⟩ := e
      rw [L.at_int]
      have h : H.smul x.val d y.val ∈ part z (label k) := by
        rw [label_add p]
        exact multiply x.property y.property d
      exact avg_self (NeZero.pos _) (nz k) h
    · rw [L.zero n l (fun d => or_iff_not_imp_left.mpr (fun h t => e ⟨d,not_ne_iff.mp h,t⟩)),
        map_zero,map_zero]

theorem coefficient (i j k : ZMod N) (d : ℤ) (x : (piece I i).V) (y : (piece I j).V) :
    F.coefficient ((L.pieces per).mul i j k) d 0 x y =
      (get I per k).f (H.smul x.val d y.val) := by
  change F.coefficient ((F.send (put I i) ⊗ₘ F.send (put I j)) ≫ L.alg.mul ≫ F.send (get I per k))
    d 0 x y = _
  rw [F.inputs,F.output,L.at_int]
  rfl

theorem product (i j k : ZMod N) (p : i+j=k) (d : ℤ) (x : (piece I i).V) (y : (piece I j).V) :
    (put I k).f (F.coefficient ((L.pieces per).mul i j k) d 0 x y) =
      H.smul x.val d y.val := by
  rw [L.coefficient]
  exact avg_self (NeZero.pos _) (nz k) (by rw [label_add p];exact multiply x.property y.property d)

theorem onto (one : Simple (𝟙_ C)) (simple : H.IsSimple)
    (occ : ∀ i : ZMod N, part z (label i) ≠ ⊥) : (L.pieces per).axis.Onto := by
  apply Pieces.onto _ one F.exactness
  intro i j p zero
  obtain ⟨y,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (occ j)
  have h := phase_span simple (NeZero.pos N) per (nz i) (nz j) (period i) m n ⊥ (by
    intro x hx d
    have t := L.product per i j 0 p d ⟨x,hx⟩ ⟨y,m⟩
    rw [zero,F.zero,map_zero] at t
    exact t.symm)
  rw [← label_add p,first] at h
  exact simple.vacuum_ne_zero (h (fixed.mpr z.map_vacuum))

#print axioms onto
end Lift
end MonsterRoute.OppositeTensor.Ordinary
