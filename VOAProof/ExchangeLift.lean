import RotatePair
import ExtendOpposite

/-! Covariance of the complete inverse-row operator under the lifts. -/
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

def liftMap (rs : Row s r) : (X).toWeakModule.Hom (X).toWeakModule where
  toLinearMap := r
  map_act := by
    intro u k x
    change r (mode (restrictedY s u) k x) = mode (restrictedY s u) k (r x)
    rw [restricted_mode,rs.lift.act,u.property g (Subgroup.mem_zpowers g)]

def baseMap (g : Aut V) : (fixedSource g).toWeakModule.Hom (fixedSource g).toWeakModule where
  toLinearMap := g.toLinearEquiv.toLinearMap
  map_act := by
    intro u k v
    change g (V.smul u.val k v) = V.smul u.val k (g v)
    rw [g.map_smul',u.property g (Subgroup.mem_zpowers g)]

theorem exchange_map {C M N P : Type} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {W₀ : VertexOperatorAlgebra C} {L : OrdVModule W₀ M} {K : OrdVModule W₀ N} {T : OrdVModule W₀ P}
    (J : LogIntertwiningOperator L.toWeakModule K.toWeakModule T.toWeakModule)
    (f : L.toWeakModule.Hom L.toWeakModule) (d : K.toWeakModule.Hom K.toWeakModule)
    (h : T.toWeakModule.Hom T.toWeakModule)
    (eq : ∀ q x y, J.val q 0 (f.toLinearMap x) (d.toLinearMap y) = h.toLinearMap (J.val q 0 x y))
    (p : ℤ) (q y x) :
    (omegaEquiv _ _ _ p J).val q 0 (d.toLinearMap y) (f.toLinearMap x) =
      h.toLinearMap ((omegaEquiv _ _ _ p J).val q 0 y x) := by
  have e : precompose f d J = postcompose h J := by
    apply (ordEquiv L K T).injective
    apply Subtype.ext
    funext t
    exact LinearMap.ext fun u => LinearMap.ext fun v => eq t u v
  have m := omega_precompose J f d p
  rw [e,omega_postcompose] at m
  exact congrArg (fun Z => Z.val q 0 y x) m.symm

theorem exchange_lift (rs : Row s r) (per : g^n = 1) (q x v) :
    (omegaEquiv _ _ _ 0 (horizontalIO s pos per)).val q 0 (r x) (g v) =
      r ((omegaEquiv _ _ _ 0 (horizontalIO s pos per)).val q 0 x v) := by
  refine exchange_map (L := fixedSource g) (K := X) (T := X) (horizontalIO s pos per)
    (baseMap g) (liftMap rs) (liftMap rs) ?_ 0 q x v
  intro l w y
  change horizontal s l (g w) (r y) = r (horizontal s l w y)
  unfold horizontal
  split
  · exact (rs.lift.act _ _ _).symm
  simp

theorem turn_read (D : Identification s t) (per : g^n = 1)
    (G : ModuleForm (fixedSource g)) {w x} (hx : x ∈ (X).weight w) (q y v) :
    G.β ((oppositeIO s t D per G).val q x y) v =
      pair X (D.iso y) (twI X (ordEquiv _ _ _ (omegaEquiv _ _ _ 0 (horizontalIO s pos per))).val w q x v) := by
  let J := ordEquiv _ _ _ (omegaEquiv _ _ _ 0 (horizontalIO s pos per))
  let f := atrans X (fixedSource g) X J.val q x (D.iso y)
  change G.β (G.contraEquiv.toLinearEquiv.symm f) v = _
  rw [← G.dualPairing_Φ]
  change dualPairing (fixedSource g) v
    (G.contraEquiv.toLinearEquiv (G.contraEquiv.toLinearEquiv.symm f)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact atrans_pairing J.property q hx _ v

theorem twist_change (rs : Row s r) (per : g^n = 1) (w q x v) :
    let J := ordEquiv _ _ _ (omegaEquiv _ _ _ 0 (horizontalIO s pos per))
    twI X J.val w q (r x) (g v) = r (twI X J.val w q x v) := by
  intro J
  have comm (j : ℕ) : (L1m X ^ j) (r x) = r ((L1m X ^ j) x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,End.mul_apply,ih]
      exact ((liftMap rs).map_act (U).conformalVector 2 _).symm
  obtain ⟨N,hN⟩ := L1m_locNil X x
  have stop (j : ℕ) (hj : j ≥ N) : (L1m X ^ j) x = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm,pow_add,End.mul_apply,hN,map_zero]
  have stop' (j : ℕ) (hj : j ≥ N) : (L1m X ^ j) (r x) = 0 := by rw [comm,stop j hj,map_zero]
  rw [twI_apply_eq_sum _ _ _ _ stop',twI_apply_eq_sum _ _ _ _ stop,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [comm,map_smul]
  exact congrArg (fun u => ((l.factorial:ℂ)⁻¹) • u) (exchange_lift rs per _ _ _)

#print axioms twist_change
end MonsterRoute.Opposite
end
