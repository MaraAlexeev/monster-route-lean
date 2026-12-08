import NormalPair

/-! Negative Virasoro modes on charge zero. Commuting a mode past
a contraction gives two shifts and the action on the remaining factor. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine AutMonster GriessDictionary SigmaTop
open VOA.IntegralLattice HeisenbergN Kissing
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
local notation "J" => Fin (rank leech)
local notation "P" => FockN (rank leech)

local notation "s" => contraction
local notation "W" => leechVOAPlus

def raiseOp (m : ℕ) : Module.End ℂ P := LvirN (rank leech) 1 (-(m : ℤ))

theorem raise_neutral (m : ℕ) (p : P) :
    leechVOA.L (-(m : ℤ)) (neutralMap p) = neutralMap (raiseOp m p) := by
  have z (n : ℤ) : chargeOsc leech 0 n = 0 := by
    unfold chargeOsc
    apply Finset.sum_eq_zero
    intro i _
    change chargeCoord leech 0 i • _ = _
    rw [chargeCoord_zero,zero_smul]
  change mode (YfullGen leech leech_even leech_posDef (omegaLatGen leech))
    (-(m : ℤ)+1) (latStateGen leech p 0) = _
  rw [mode_YfullGen_omega_eq_LLGen,LLGen_tmul leech leech_posDef,z,LinearMap.zero_apply]
  simp only [map_zero,Int.cast_zero,mul_zero,zero_smul,ite_self,add_zero]
  simp [latStateGen,neutralMap,raiseOp]

theorem omega_neutral :
    (leechVOAPlus.conformalVector : LatModuleGen leech) =
      neutralMap ((1/2 : ℂ) • s 1 1) := by
  rw [w_sum,Submodule.coe_smul,Submodule.coe_sum,contraction,map_smul,map_sum]
  simp only [qp_coe]

private theorem neutral_inj : Function.Injective neutralMap := by
  intro x y h
  have e := congrArg (coordEα leech 0) (show latStateGen leech x 0 = latStateGen leech y 0 from h)
  simpa only [LatGen.coordEα_latStateGen,ite_true] using e

private theorem on_one (t : ℤ) (lo : 0 ≤ t) (hi : t ≤ 2) :
    raiseOp (t.toNat+2) 1 = (1/2 : ℂ) • ∑ a, creationPair a a t := by
  apply neutral_inj
  rw [← raise_neutral,show -((t.toNat+2 : ℕ) : ℤ) = -t-2 by omega]
  let f : LatModuleGen leech →ₗ[ℂ] LatModuleGen leech :=
    { toFun := fun x => leechVOA.smul x (-t-1) (neutralMap 1)
      map_add' := fun _ _ => leechVOA.smul_add_left _ _ _ _
      map_smul' := fun _ _ => leechVOA.smul_smul_left _ _ _ _ }
  change leechVOA.smul (leechVOAPlus.conformalVector : LatModuleGen leech)
    (-t-2+1) (neutralMap 1) = _
  rw [show -t-2+1 = -t-1 by ring]
  change f _ = _
  rw [w_sum,Submodule.coe_smul,Submodule.coe_sum,map_smul,map_sum,map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun a _ => ?_)
  change leechVOA.smul _ _ _ = _
  rw [qp_on,boson_pair a a (show low 1 from by intro i m hm; simp) t lo hi]
  simp

theorem raise_one_1 : raiseOp 1 1 = 0 :=
  LvirN_vacuum (rank leech) 1 (m := -1) (by decide)

theorem raise_one_2 : raiseOp 2 1 = (1/2 : ℂ) • s 1 1 := on_one 0 le_rfl (by decide)

theorem raise_one_3 : raiseOp 3 1 = s 1 2 := by
  have h := on_one 1 (by decide) (by decide)
  norm_num [creationPair,Finset.sum_add_distrib,← contraction.eq_def] at h
  rw [h,contraction_comm 2 1]
  module

theorem raise_one_4 : raiseOp 4 1 = s 1 3 + (1/2 : ℂ) • s 2 2 := by
  have h := on_one 2 (by decide) (by decide)
  norm_num [creationPair,Finset.sum_add_distrib,← contraction.eq_def] at h
  rw [h,contraction_comm 3 1]
  module

private theorem raise_osc (m r : ℕ) (hr : 0 < r) (a : J) (p : P) :
    raiseOp m (osc r a * p) =
      (r : ℂ) • (osc (r+m) a * p) + osc r a * raiseOp m p := by
  have e := LvirN_oscN (rank leech) 1 one_ne_zero a (-(m : ℤ)) (-(r : ℤ)) p
  rw [oscN_neg _ _ _ (by omega),oscN_neg _ _ _ (by omega),
      mulXN_apply,mulXN_apply,mulXN_apply,
      show (-(-(r : ℤ))-1).toNat = r-1 by omega,
      show (-(-(m : ℤ)+ -r)-1).toNat = r+m-1 by omega] at e
  push_cast at e
  simp only [neg_neg] at e
  exact e

theorem raise_product (m r t : ℕ) (hr : 0 < r) (ht : 0 < t) (p : P) :
    raiseOp m (s r t * p) =
      (r : ℂ) • (s (r+m) t * p) + (t : ℂ) • (s r (t+m) * p) + s r t * raiseOp m p := by
  simp only [contraction,Finset.sum_mul,map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc,raise_osc m r hr,raise_osc m t ht]
  algebra with ℂ

theorem raise_single (m r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    raiseOp m (s r t) =
      (r : ℂ) • s (r+m) t + (t : ℂ) • s r (t+m) + s r t * raiseOp m 1 := by
  simpa only [mul_one] using raise_product m r t hr ht 1

#print axioms raise_neutral
#print axioms raise_product
#print axioms raise_one_4
end MonsterRoute.Canonical.ZhuTest
