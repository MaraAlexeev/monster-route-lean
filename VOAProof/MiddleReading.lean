import FirstSwap
import RemoveDual
import VOA.Huang.ATransformMain

/-! Evaluate the middle adjoint at a quasi-primary vector. Only one
term of its finite L₁ sum remains. -/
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


open VOA.LogTensor VOA.Huang.ATransform VOA.Huang.LiRegular
variable {C M : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    {R : VertexOperatorAlgebra C} {U : OrdVModule R A} {X : OrdVModule R M} {T : OrdVModule R B}

def middle (f : ModuleForm U) (b : ModuleForm T) (X : OrdVModule R M)
    (Y : LogIntertwiningOperator X.toWeakModule U.toWeakModule T.toWeakModule) :
    LogIntertwiningOperator X.toWeakModule T.toWeakModule U.toWeakModule :=
  let Z := atransMap X U T (ordEquiv X U T Y)
  let L := (ordEquiv X (contragredientModule T) (contragredientModule U)).symm Z
  postcompose (fromDual f) (precompose (ident X.toWeakModule) (toDual b) L)

theorem middle_plain (f : ModuleForm U) (b : ModuleForm T) (X : OrdVModule R M)
    (Y : LogIntertwiningOperator X.toWeakModule U.toWeakModule T.toWeakModule)
    (x y q j) : (middle f b X Y).val q (j+1) x y = 0 := by
  exact map_zero (fromDual f).toLinearMap

theorem middle_sum (f : ModuleForm U) (b : ModuleForm T) (X : OrdVModule R M)
    (Y : LogIntertwiningOperator X.toWeakModule U.toWeakModule T.toWeakModule)
    {x h} (hx : x ∈ X.weight h) (y : B) (v : A) (q : ℂ) {N : ℕ}
    (stop : ∀ j ≥ N, (L1m X ^ j) x = 0) :
    f.β ((middle f b X Y).val q 0 x y) v =
      VOA.Huang.ATransform.phase h • ∑ j ∈ range N, ((j.factorial:ℂ)⁻¹) •
        b.β y (Y.val (2*h-q-2-j) 0 ((L1m X ^ j) x) v) := by
  let Z := ordEquiv X U T Y
  let t := atrans X U T Z.val q x (b.Φ y)
  change f.β (f.contraEquiv.toLinearEquiv.symm t) v = _
  rw [← f.dualPairing_Φ]
  change dualPairing U v (f.contraEquiv.toLinearEquiv (f.contraEquiv.toLinearEquiv.symm t)) = _
  rw [LinearEquiv.apply_symm_apply]
  unfold t
  rw [atrans_pairing Z.property _ hx,twI_apply_eq_sum _ _ _ _ stop,b.dualPairing_Φ,
    map_smul,map_sum]
  simp only [map_smul]
  rfl

def ordered (f : ModuleForm U) (b : ModuleForm T) (X : OrdVModule R M)
    (Y : LogIntertwiningOperator X.toWeakModule U.toWeakModule T.toWeakModule) (p : ℤ) :
    IntertwiningOperator T X U :=
  ordEquiv _ _ _ (omegaEquiv _ _ _ p (middle f b X Y))

theorem ordered_live (f : ModuleForm U) (b : ModuleForm T) (X : OrdVModule R M)
    (Y : LogIntertwiningOperator X.toWeakModule U.toWeakModule T.toWeakModule) (p : ℤ)
    {x h} (hx : x ∈ X.weight h) (short : L1m X x = 0)
    {y v q} (live : b.β y (Y.val q 0 x v) ≠ 0) :
    ∃ t, (ordered f b X Y p).val t y x ≠ 0 := by
  have stop : ∀ j : ℕ, 1 ≤ j → (L1m X ^ j) x = 0 := by
    intro j hj
    cases j with
    | zero => omega
    | succ j => rw [pow_succ,End.mul_apply,short,map_zero]
  have ne : (middle f b X Y).val (2*h-q-2) 0 x y ≠ 0 := by
    intro z
    have t := middle_sum f b X Y hx y v (2*h-q-2) stop
    rw [z,map_zero,LinearMap.zero_apply,sum_range_one] at t
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,End.one_apply,
      Nat.cast_zero,sub_zero,show 2*h-(2*h-q-2)-2 = q by ring] at t
    exact smul_ne_zero (VOA.Huang.ATransform.phase_ne_zero _) live t.symm
  obtain ⟨t,j,nz⟩ := skew_live (middle f b X Y) p ne
  exact ordinary_pair X _ nz

#print axioms middle_sum
#print axioms ordered_live
end MonsterRoute.PowerSectors.Desc
end
