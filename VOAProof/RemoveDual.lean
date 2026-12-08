import RestrictedForm
import VOA.Modules.LogTensorOrdinary
import VOA.Modules.LogTensorPrecompose
import VOA.Modules.LogTensorPostcompose

/-! Use invariant forms to remove the restricted duals on both
ordinary legs of an intertwining operator over a common subalgebra. -/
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


open VOA.LogTensor
variable {C M : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    {R : VertexOperatorAlgebra C} {U : OrdVModule R A} {T : OrdVModule R B}

def toDual (f : ModuleForm U) :
    U.toWeakModule.Hom (contragredientModule U).toWeakModule where
  toLinearMap := f.Φ
  map_act := fun u p x => f.Φ_act u p x

def fromDual (f : ModuleForm U) :
    (contragredientModule U).toWeakModule.Hom U.toWeakModule where
  toLinearMap := f.contraEquiv.toLinearEquiv.symm.toLinearMap
  map_act := by
    intro u p y
    let e := f.contraEquiv.toLinearEquiv
    change e.symm ((contragredientModule U).toWeakModule.act u p y) = U.toWeakModule.act u p (e.symm y)
    apply e.injective
    rw [e.apply_symm_apply]
    have h : e (U.toWeakModule.act u p (e.symm y)) =
        (contragredientModule U).toWeakModule.act u p (e (e.symm y)) := (toDual f).map_act u p _
    rw [h,e.apply_symm_apply]

def ident (X : WeakModule R M) : X.Hom X := ⟨LinearMap.id,fun _ _ _ => rfl⟩

def removeDual (f : ModuleForm U) (b : ModuleForm T) (X : WeakModule R M)
    (Y : LogIntertwiningOperator (contragredientModule T).toWeakModule X (contragredientModule U).toWeakModule) :
    LogIntertwiningOperator T.toWeakModule X U.toWeakModule :=
  postcompose (fromDual f) (precompose (toDual b) (ident X) Y)

theorem removeDual_ne (f : ModuleForm U) (b : ModuleForm T) (X : WeakModule R M)
    {Y : LogIntertwiningOperator (contragredientModule T).toWeakModule X (contragredientModule U).toWeakModule}
    (live : Y ≠ 0) : removeDual f b X Y ≠ 0 := by
  intro no
  apply live
  apply Subtype.ext
  funext q k
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := b.Φ_surjective y
  have t := congrArg (fun Z : LogIntertwiningOperator T.toWeakModule X U.toWeakModule =>
    Z.val q k w x) no
  apply f.contraEquiv.toLinearEquiv.symm.injective
  change f.contraEquiv.toLinearEquiv.symm (Y.val q k (b.Φ w) x) =
    f.contraEquiv.toLinearEquiv.symm 0
  rw [map_zero]
  exact t

theorem ordinary_pair (X : OrdVModule R M)
    (Y : LogIntertwiningOperator T.toWeakModule X.toWeakModule U.toWeakModule)
    {q j w x} (ne : Y.val q j w x ≠ 0) : ∃ p, (ordEquiv T X U Y).val p w x ≠ 0 := by
  by_contra! no
  apply ne
  have e := congrArg (fun Z : LogIntertwiningOperator T.toWeakModule X.toWeakModule U.toWeakModule =>
    Z.val q j w x) ((ordEquiv T X U).symm_apply_apply Y)
  rw [← e]
  change ofOrd (ordEquiv T X U Y).val q j w x = 0
  cases j with
  | zero => exact no q
  | succ j => rfl

theorem remove_pair (f : ModuleForm U) (b : ModuleForm T) (X : OrdVModule R M)
    (Y : LogIntertwiningOperator (contragredientModule T).toWeakModule X.toWeakModule
      (contragredientModule U).toWeakModule)
    {q j w x} (ne : Y.val q j (b.Φ w) x ≠ 0) :
    ∃ p, (ordEquiv T X U (removeDual f b _ Y)).val p w x ≠ 0 := by
  apply ordinary_pair X _ (q := q) (j := j)
  change f.contraEquiv.toLinearEquiv.symm (Y.val q j (b.Φ w) x) ≠ 0
  exact (map_ne_zero_iff _ f.contraEquiv.toLinearEquiv.symm.injective).mpr ne

#print axioms remove_pair
#print axioms toDual
#print axioms removeDual_ne
end MonsterRoute.PowerSectors.Desc
end
