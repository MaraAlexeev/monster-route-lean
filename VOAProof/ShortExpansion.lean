import ShellAverage

/-! Below weight eight, the two terms of equal charge disappear.
The signs from the lattice cocycle cancel in the normalized product. -/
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

def neutralMap : P →ₗ[ℂ] LatModuleGen leech where
  toFun p := latStateGen leech p 0
  map_add' p q := latStateGen_add_boson leech p q 0
  map_smul' c p := latStateGen_smul_boson leech c p 0

private theorem charged (x y : leech.carrier) (n : ℕ) :
    leechVOA.smul (latChargeGen leech x) (3-n) (latChargeGen leech y) =
      latticeCocycle leech x y • latStateGen leech
        (if 0 ≤ (n : ℤ)-4-leech.form x y then vSchur leech x ((n : ℤ)-4-leech.form x y).toNat
        else 0) (x+y) := by
  change leechVOA.smul _ _ (latStateGen leech (vacuumN _) y) = _
  rw [leechVOA_smul_latChargeGen_state,EEVec_vacuum,show -(3-(n : ℤ))-1 = n-4 by ring]

private theorem same_short {x : leech.carrier} (hx : leech.form x x = 4)
    (n : ℕ) (hn : n < 8) :
    leechVOA.smul (latChargeGen leech x) (3-n) (latChargeGen leech x) = 0 := by
  rw [charged,hx,ite_eq_right (by omega)]
  simp [latStateGen]

private theorem opposite_short {x : leech.carrier} (hx : leech.form x x = 4) (n : ℕ) :
    leechVOA.smul (latChargeGen leech x) (3-n) (latChargeGen leech (-x)) =
      latticeCocycle leech x x • neutralMap (vSchur leech x n) := by
  rw [charged,map_neg,hx,show (n : ℤ)-4- -4 = n by ring,ite_eq_left (by omega),
    Int.toNat_natCast,add_neg_cancel,latticeCocycle_neg_right]
  rfl

def evenSchur (x : leech.carrier) (n : ℕ) : P :=
  (1/2 : ℂ) • (vSchur leech x n + vSchur leech (-x) n)

theorem short_expansion {x : leech.carrier} (hx : leech.form x x = 4)
    (n : ℕ) (hn : n < 8) :
    (shortProduct n x : LatModuleGen leech) = neutralMap (evenSchur x n) := by
  have neg : leech.form (-x) (-x) = 4 := by simp [hx]
  have opp := opposite_short neg n
  rw [neg_neg,latticeCocycle_neg_left,latticeCocycle_neg_right] at opp
  let c := latticeCocycle leech x x
  have nz : 2 * c ≠ 0 := mul_ne_zero (by norm_num)
    (left_ne_zero_of_mul (by unfold c; rw [latticeCocycle_sq]; exact one_ne_zero))
  let u := latChargeGen leech x
  let v := latChargeGen leech (-x)
  change (2*c)⁻¹ • leechVOA.smul (u+v) (3-n) (u+v) = _
  dsimp only [u,v]
  rw [PreVertexAlgebra.smul_add_left,PreVertexAlgebra.smul_add_right,
    PreVertexAlgebra.smul_add_right,same_short hx n hn,same_short neg n hn,
    opposite_short hx,opp,zero_add,add_zero,evenSchur,map_smul,map_add,← smul_add,smul_smul]
  congr 1
  change (2*c)⁻¹ * c = 1/2
  field_simp [right_ne_zero_of_mul nz]

theorem shell_expansion (S : System leech) (n : ℕ) (hn : n < 8) :
    (shellSum S n : LatModuleGen leech) =
      neutralMap ((98280 : ℂ)⁻¹ • ∑ i, evenSchur (S.v i) n) := by
  simp only [shellSum,Submodule.coe_smul,Submodule.coe_sum,
    fun i => short_expansion (S.norm i) n hn,map_smul,map_sum]

#print axioms shell_expansion
end MonsterRoute.Canonical.ZhuTest
