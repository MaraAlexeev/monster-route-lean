import AlignColumn
import OppositeLive
import VOA.Modules.LogTensorSkewNatural

/-! Exchange and adjunction respect the calibrated pairing, including
all descendants. Thus the inverse-row product extends the returns. -/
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

open VOA.Huang.ATransform VOA.Huang.LiRegular VOA.LogSkew

theorem adjoint_change (H : (X).toWeakModule.Hom (R).toWeakModule)
    (B₀ : IntertwiningOperator X (fixedSource g) X)
    (B₁ : IntertwiningOperator X (fixedSource g) R)
    (comm : ∀ q x v, B₁.val q x v = H.toLinearMap (B₀.val q x v))
    (f : RestrictedDual X) (d : RestrictedDual R)
    (cal : ∀ x, pair X f x = pair R d (H.toLinearMap x))
    (q : ℂ) (x : s.carrier) :
    atrans X (fixedSource g) X B₀.val q x f = atrans X (fixedSource g) R B₁.val q x d := by
  have all : x ∈ ⨆ w, (X).weight w := by rw [(X).isInternal.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction (X).weight
    (motive := fun x => atrans X (fixedSource g) X B₀.val q x f =
      atrans X (fixedSource g) R B₁.val q x d)
    all ?_ (by simp) (by intro x y a b;simp only [map_add,LinearMap.add_apply,a,b])
  intro w y hy
  obtain ⟨N,hN⟩ := L1m_locNil X y
  have stop (j : ℕ) (hj : j ≥ N) : (L1m X ^ j) y = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm,pow_add,End.mul_apply,hN,map_zero]
  apply restrictedDual_ext_of_pairing
  intro _ v _
  rw [atrans_pairing B₀.property q hy,atrans_pairing B₁.property q hy,pair_value,pair_value,cal,
    twI_apply_eq_sum _ _ _ _ stop,twI_apply_eq_sum _ _ _ _ stop]
  simp only [map_smul,map_sum,comm]

def turned (D : Identification s t) (per : g^n = 1) (G : ModuleForm (fixedSource g)) :
    IntertwiningOperator Y X (fixedSource g) :=
  ordEquiv _ _ _ (omegaEquiv _ _ _ (-0-1)
    ((ordEquiv _ _ _).symm (oppositeIO s t D per G)))

theorem extension_value (D : Identification s t) (per : g^n = 1)
    (H : (X).toWeakModule.Hom (R).toWeakModule)
    (K : (R).toWeakModule.Hom (Y).toWeakModule)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (cal : ∀ w x, pair X (D.iso (K.toLinearMap w)) x = Q.form w (H.toLinearMap x))
    (q w x) :
    (turned D per (sourceForm g iv rd)).val q (K.toLinearMap w) x =
      (genuine pos per iv rd iq rq H 0 (-0-1)).val q w x := by
  let G := sourceForm g iv rd
  let J := alongForm e iq rq
  let L := (ordEquiv _ _ _).symm (oppositeIO s t D per G)
  let M := middle G J X (firstSwap pos per H 0)
  have eq : precompose (ident (X).toWeakModule) K L = M := by
    apply (ordEquiv _ _ _).injective
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    let B₀ := ordEquiv _ _ _ (omegaEquiv _ _ _ 0 (horizontalIO s pos per))
    let B₁ := ordEquiv _ _ _ (firstSwap pos per H 0)
    have h (l y a) : B₁.val l y a = H.toLinearMap (B₀.val l y a) := by
      dsimp only [B₁,firstSwap]
      rw [omega_postcompose]
      rfl
    have a (y) : pair X (D.iso (K.toLinearMap v)) y = pair R (J.Φ v) (H.toLinearMap y) := by
      rw [cal]
      exact (J.dualPairing_Φ v _).symm
    exact congrArg G.contraEquiv.toLinearEquiv.symm
      (adjoint_change H B₀ B₁ h _ _ a p u)
  have m := omega_precompose L (ident (X).toWeakModule) K (-0-1)
  rw [eq] at m
  exact congrArg (fun Z => Z.val q 0 w x) m.symm

#print axioms extension_value
end MonsterRoute.Opposite
end
