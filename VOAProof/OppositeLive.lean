import ShortOpposite

/-! The opposite-row operator has a nonzero coefficient on every
pair of nonzero input vectors, with no phase or weight restriction. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    (s : Sample (g^i) n) (t : Sample (g^j) n)
local notation "pos" => (NeZero.pos n)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)


open VOA.LogSkew VOA.Huang.LiRegular VOA.Huang.ATransform

theorem kill_translation (D : Identification s t) (per : g^n = 1)
    {y} (short : L1m Y y = 0) (x : s.carrier) :
    pair X (D.iso y) (Lm1 (X).toWeakModule x) = 0 := by
  change mode (restrictedY t (U).conformalVector) 2 y = 0 at short
  rw [restricted_mode] at short
  have z := congrArg D.iso short
  change D.iso (t.twist.YM V.conformalVector (2*n) y) = D.iso 0 at z
  rw [D.intertwine,map_zero] at z
  have pi : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  have h := adjoint X s.twist pi rfl _ _ V.conformal_mem (2*n) 3 (by decide) (D.iso y) x
  rw [z,map_zero,LinearMap.zero_apply,sum_eq_single 0] at h
  · rw [show H V 0 V.conformalVector = V.conformalVector by simp [H],
      show idx n 2 (2*n) 0 = 0*n by unfold idx;push_cast;ring,
      show negOnePow 2 = 1 by norm_num [negOnePow],one_mul] at h
    change pair X (D.iso y) (mode (restrictedY s (U).conformalVector) 0 x) = 0
    rw [restricted_mode]
    exact h.symm
  · intro a _ ne
    cases a with
    | zero => contradiction
    | succ a => simp [H,L_one_pow_succ_conformalVector]
  simp

theorem short_live (D : Identification s t) (per : g^n = 1) (F : ModuleForm (fixedSource g))
    {w x y} (hx : x ∈ (X).weight w) (nx : x ≠ 0) (ny : y ≠ 0)
    (sx : L1m X x = 0) (sy : L1m Y y = 0) :
    ∃ q, (oppositeIO s t D per F).val q x y ≠ 0 := by
  obtain ⟨v,k,live⟩ := reads_one s per nx (show D.iso y ≠ 0 from
    fun e => ny (D.iso.injective (e.trans (map_zero _).symm)))
  let q := (k:ℂ)/n
  let B := omegaEquiv _ _ _ 0 (horizontalIO s pos per)
  let Z := ordEquiv X (fixedSource g) X B
  let a := atrans X (fixedSource g) X Z.val (2*w-q-2) x (D.iso y)
  have stop (j : ℕ) (hj : j ≥ 1) : (L1m X ^ j) x = 0 := by
    cases j with
    | zero => omega
    | succ j => rw [pow_succ,End.mul_apply,sx,map_zero]
  refine ⟨2*w-q-2,fun zero => ?_⟩
  have z : F.contraEquiv.toLinearEquiv.symm a = 0 := zero
  have eq : dualPairing (fixedSource g) v a = 0 := by
    rw [show a = 0 from F.contraEquiv.toLinearEquiv.symm.injective (z.trans (map_zero _).symm),map_zero]
  unfold a at eq
  rw [atrans_pairing Z.property _ hx,twI_apply_eq_sum _ _ _ _ stop,sum_range_one,pair_value] at eq
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,End.one_apply,
    Nat.cast_zero,sub_zero,show 2*w-(2*w-q-2)-2 = q by ring,map_smul] at eq
  have e := skew_test (horizontalIO s pos per) 0 (v := v) (x := x) (fun _ _ => rfl) q
    (pair X (D.iso y)) (kill_translation s t D per sy)
  have h : pair X (D.iso y) (B.val q 0 x v) = omegaPhase 0 q • pair X (D.iso y) (horizontal s q v x) := e
  rw [show horizontal s q v = s.twist.YM v k from on_grid pos _ _] at h
  exact smul_ne_zero (VOA.Huang.ATransform.phase_ne_zero _)
    (show pair X (D.iso y) (B.val q 0 x v) ≠ 0 by rw [h]; exact smul_ne_zero (omegaPhase_ne_zero _ _) live) eq

theorem every_pair (D : Identification s t) (per : g^n = 1) (F : ModuleForm (fixedSource g))
    {x y} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ q, (oppositeIO s t D per F).val q x y ≠ 0 := by
  let J := oppositeIO s t D per F
  by_contra! no
  obtain ⟨w,u,hu,nu,su,zu⟩ := short_in X (fun a => ∀ q, J.val q a y = 0)
    (by simp) (by intro a b ha hb q; simp [ha q,hb q])
    (by intro c a ha q;simp [ha q]) (fun v k _ h => silent_left J h v k) no nx
  obtain ⟨_,v,_,nv,sv,zv⟩ := short_in Y (fun b => ∀ q, J.val q u b = 0)
    (by simp) (by intro a b ha hb q;simp [ha q,hb q])
    (by intro c a ha q;simp [ha q]) (fun v k _ h => silent_right J h v k) zu ny
  obtain ⟨q,nq⟩ := short_live s t D per F hu nu nv su sv
  exact nq (zv q)

#print axioms every_pair
end MonsterRoute.Opposite
end
