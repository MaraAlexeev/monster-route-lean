import MirrorInterval
import VOA.Huang.BraidingTranslate
import VOA.Huang.AssocExpansion

/-! Read the opposite order from the exterior identity with exchanged
inputs. The positive half turn in skew symmetry gives exactly the
principal value on the negative real collision coordinate. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.SkewIntertwiner VOA.Huang VOA.Huang.MatrixCoeff VOA.Huang.AssocTarget
open VOA.Huang.AssocExpansion VOA.Huang.BraidingSkew Channels Crossing
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}
    {K : IntertwiningModes Q.carrier T.carrier S.carrier}
    {L : IntertwiningModes P.carrier R.carrier T.carrier}
    {H : IntertwiningModes N.carrier R.carrier S.carrier}
    {G : IntertwiningModes P.carrier Q.carrier N.carrier}
    {C : IntertwiningModes Q.carrier P.carrier N.carrier}

private theorem iterate_smul (H : IntertwiningModes N.carrier R.carrier S.carrier)
    (C : IntertwiningModes Q.carrier P.carrier N.carrier)
    (f : S.carrier →ₗ[ℂ] ℂ) (v : Q.carrier) (u : P.carrier) (x : R.carrier)
    (σ ν y z d : ℂ) :
    iterValue H (d • C) f v u x σ ν y z = d * iterValue H C f v u x σ ν y z := by
  unfold iterValue
  rw [← tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp [iterCoeff,mul_assoc]

theorem reverse_near (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW) (l : IsIntertwiningOperator P.isMod R.isMod T.isMod L)
    (h : IsIntertwiningOperator N.isMod R.isMod S.isMod H)
    (g : IsIntertwiningOperator P.isMod Q.isMod N.isMod G)
    (c : IsIntertwiningOperator Q.isMod P.isMod N.isMod C)
    {α β γ δ : ℂ} {u : P.carrier} {v : Q.carrier} {x : R.carrier}
    {f : S.carrier →ₗ[ℂ] ℂ}
    (hu : u ∈ P.isMod.weight α) (hv : v ∈ Q.isMod.weight β) (hx : x ∈ R.isMod.weight γ)
    (hf : SupportedAt S.isMod f δ) (a d : ℂ)
    (swap : skewModes (Lm1 N.isMod.toWeakModule) omegaPhase G = d • C)
    (outer : ∀ z : ℝ, 1 < z → z < 2 →
      a * complete (fun m => prodCoeff K L f v u x m ((β+α+γ-δ-2)-m)) z =
        complete (fun m => iterCoeff H C f v u x m ((β+α+γ-δ-2)-m)) ((z:ℂ)-1)) :
    ∀ z : ℝ, 2/3 < z → z < 1 →
      (d*a) * complete (fun m => prodCoeff K L f v u x ((α+β+γ-δ-2)-m) m) z =
        complete (fun m => iterCoeff H G f u v x m ((α+β+γ-δ-2)-m)) ((z:ℂ)-1) := by
  intro z lo hi
  have pos : 0 < z := by linarith
  have big : 1 < 1/z := (lt_div_iff₀ pos).mpr (by linarith)
  have small : 1/z < 2 := (div_lt_iff₀ pos).mpr (by linarith)
  let σ := β+α+γ-δ-2
  let ν := β+α-1-N.h
  have a₁ := outer (1/z) big small
  rw [← product_value l hu hx,← iterate_value c hv hu] at a₁
  have left := prodValue_scale K L f v u x σ (α+γ-1-T.h) pos
    (show (0:ℝ) ≤ 1/z by positivity) (show (0:ℝ) ≤ 1 by norm_num)
  have right := iterValue_scale H C f v u x σ ν pos
    (show 0 ≤ 1/z-1 by linarith) (show (0:ℝ) ≤ 1 by norm_num)
  have eq : z*(1/z) = 1 := by field_simp
  rw [eq,mul_one,Complex.ofReal_one] at left
  rw [mul_sub,eq,mul_one,Complex.ofReal_sub (1/z) 1,Complex.ofReal_one] at right
  have exchange := iterValue_skew su q p r s h g hv hu hx hf
    (show 0 < 1-z by linarith) (show 2*(1-z)<z by linarith)
  rw [swap,iterate_smul,show z+(1-z)=1 by ring,Complex.ofReal_one,Complex.ofReal_sub,
    Complex.ofReal_one,neg_sub] at exchange
  rw [add_comm α β,← reverse_value l hu hx,← iterate_value g hu hv,add_comm α β]
  change (d*a) * prodValue K L f v u x σ _ 1 z = iterValue H G f u v x σ ν ((z:ℂ)-1) 1
  rw [Complex.ofReal_sub,Complex.ofReal_one] at right
  rw [← exchange,left,right]
  change a * prodValue K L f v u x σ _ (↑(1/z : ℝ)) 1 =
    iterValue H C f v u x σ ν ((↑(1/z : ℝ):ℂ)-1) 1 at a₁
  rw [← a₁]
  ring

#print axioms reverse_near
end MonsterRoute.Reflection.Single.Series
end
