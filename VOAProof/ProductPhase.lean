import ExchangeLift

/-! Both orders of the inverse product respect multiplication of
the phase labels, on arbitrary sums of weights. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {t : Sample (g^j) n} {a : End ℂ t.carrier}
    {z : Aut W} {b : ℂ} {e : ExtendsFixed g W}
    {F : InvariantForm V} {Q : InvariantForm W}
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "R" => (along e)

open VOA.LogSkew

def Rotates (D : Identification s t) (r : End ℂ s.carrier) (a : End ℂ t.carrier) : Prop :=
  ∀ y x, pair X (D.iso (a y)) (r x) = pair X (D.iso y) x

theorem product_turn (D : Identification s t) (per : g^n = 1) (rs : Row s r)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (rot : Rotates D r a) (q x y) :
    let J := oppositeIO s t D per (sourceForm g iv rd)
    J.val q (r x) (a y) = g (J.val q x y) := by
  intro J
  have all : x ∈ ⨆ w, (X).weight w := by rw [(X).isInternal.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction (X).weight
    (motive := fun x => J.val q (r x) (a y) = g (J.val q x y)) all ?_
    (by simp) (by intro x u h k;simp only [map_add,LinearMap.add_apply,h,k])
  intro w u hu
  apply sub_eq_zero.mp
  apply (sourceForm g iv rd).nondeg
  intro v
  obtain ⟨v,rfl⟩ := g.toLinearEquiv.surjective v
  change F.form (J.val q (r u) (a y) - g (J.val q u y)) (g v) = 0
  rw [map_sub,LinearMap.sub_apply,DoubleCover.invariant iv]
  apply sub_eq_zero.mpr
  have h : r u ∈ (X).weight w := hom_grade X X (liftMap rs) hu
  exact (turn_read D per (sourceForm g iv rd) h q (a y) (g v)).trans
    (by rw [twist_change rs per,show ∀ y x, pair X (D.iso (a y)) (r x) = pair X (D.iso y) x from rot];exact (turn_read D per (sourceForm g iv rd) hu q y v).symm)

theorem turned_turn (D : Identification s t) (per : g^n = 1) (rs : Row s r) (rt : Row t a)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (rot : Rotates D r a) (q x y) :
    let J := turned D per (sourceForm g iv rd)
    J.val q (a y) (r x) = g (J.val q y x) := by
  exact exchange_map (L := X) (K := Y) (T := fixedSource g)
    ((ordEquiv _ _ _).symm (oppositeIO s t D per (sourceForm g iv rd)))
    (liftMap rs) (liftMap rt) (baseMap g) (product_turn D per rs iv rd rot) (-0-1) q y x

theorem product_phase (D : Identification s t) (per : g^n = 1) (rs : Row s r) (rt : Row t a)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (rot : Rotates D r a) {b c : ℂ} {x y} (hx : r x = b • x) (hy : a y = c • y) (q) :
    (oppositeIO s t D per (sourceForm g iv rd)).val q x y ∈ part g (b*c) ∧
    (turned D per (sourceForm g iv rd)).val q y x ∈ part g (b*c) := by
  constructor
  · rw [mem,← product_turn D per rs iv rd rot,hx,hy,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm c b]
  rw [mem,← turned_turn D per rs rt iv rd rot,hx,hy,map_smul,map_smul,LinearMap.smul_apply,smul_smul]

#print axioms product_phase
end MonsterRoute.Opposite
end
