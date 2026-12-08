import ZhuFrames
import VOA.Moonshine.AutSigma
import VOA.Moonshine.MoonshineLRLiftExtraAut

/-! Triality moves one half of the twisted sector into the lattice
part. A charge operator interchanges the two halves. Consequently
conformal copies of the lattice part span all of Moonshine. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

open VOA.LatGen ConwayNorton.M8 M8hKey SigmaAssemble FrameT Extraspecial
open scoped TensorProduct
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private def mu : leech.carrier := ⟨Leech.uVec, Or.inr (by simp)⟩

private theorem flip (s : ZMod 2) {x : TP} (hx : x ∈ TPframe (s+1)) :
    extraPlusIsometry mu x ∈ TPframe s := by
  have sign := frameJ_comm_sign leech leech_even leech_isUnit_det_gramMat frameW mu
  rw [frameW_sign,chiSign,show frameChar mu = 1 from frameChar_uVec,sgn_one] at sign
  have anti (y : Tw) :
      frameJL.lTensor _ (extraLeechPhi mu y) = -(extraLeechPhi mu (frameJL.lTensor _ y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,neg_add]
    | tmul p t =>
      have a := LinearMap.congr_fun sign t
      rw [Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,neg_one_smul] at a
      rw [extraLeechPhi,extraPhi_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,extraPhi_tmul]
      exact (congrArg (p ⊗ₜ[ℂ] ·) a).trans (TensorProduct.tmul_neg _ _)
  rw [mem_TPframe,mem_twFrameL] at hx
  rw [mem_TPframe,mem_twFrameL]
  change frameJL.lTensor _ (extraPlusFormScalar mu • extraLeechPhi mu x.val) =
    sgn s • (extraPlusFormScalar mu • extraLeechPhi mu x.val)
  rw [map_smul,anti,hx,map_smul,Extraspecial.sgn_add,sgn_one,mul_neg_one,neg_smul,neg_neg,smul_comm]

theorem triality_cover (S : Submodule ℂ Vnat)
    (h : ∀ j : Inclusion leechVOAPlus VnatVOA, ∀ x, j.f x ∈ S) : S = ⊤ := by
  have move (g : Aut VnatVOA) (x : Vnat) (a : SkewVP) (e : g x = (a,0)) : x ∈ S := by
    have t := h ((asInclusion g⁻¹).comp inversionEmbedding) a
    change (g⁻¹ : Aut VnatVOA) (a,0) ∈ S at t
    rw [← e] at t
    exact (g.toLinearEquiv.symm_apply_apply x) ▸ t
  have left (x) (hx : x ∈ TPframe Dnat.s) :
      sigmaAut ((0,x) : Vnat) = (Dnat.Ψ x,0) := sigNat_Ts Dnat hx
  apply eq_top_iff.mpr
  rintro ⟨a,b⟩ _
  have m : b ∈ TPframe Dnat.s ⊔ TPframe (Dnat.s+1) := by
    rw [(TPframe_isCompl' Dnat.s).sup_eq_top]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp m
  have p := move sigmaAut _ _ (left x hx)
  have q : ((0,y) : Vnat) ∈ S := by
    refine move (sigmaAut * extraVnatAut mu) (0,y) (Dnat.Ψ (extraPlusIsometry mu y)) ?_
    change sigmaAut (extraVnatAut mu ((0,y) : Vnat)) = _
    rw [extraVnatAut_apply,map_zero]
    exact left _ (flip _ hy)
  have r : ((a,0) : Vnat) ∈ S := h inversionEmbedding a
  simpa using S.add_mem r (S.add_mem p q)

#print axioms triality_cover
end MonsterRoute.Canonical.ZhuTest
