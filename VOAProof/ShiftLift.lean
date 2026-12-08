import ShiftModels

/-! The lift on the full shifted Fock space. In twist i the momentum
is x + jR/30 with j = 30-i. The constant phase 31j is essential for
matching the fixed space to the neighbour's glue condition. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen Module

abbrev FockSpace := LatModuleGen triple

def liftPhase (j : ℕ) (x : triple.carrier) : ℂ :=
  ((zeta ^ (F diagonal x + 31 * (j : ℤ)) : ℂˣ) : ℂ)

def sectorLift (j : ℕ) : End ℂ FockSpace :=
  ((zeta ^ (31 * (j : ℤ)) : ℂˣ) : ℂ) • principalShift.toLinearEquiv.toLinearMap

theorem lift_coord (j : ℕ) (x : triple.carrier) (v : FockSpace) :
    coordEα triple x (sectorLift j v) = liftPhase j x • coordEα triple x v := by
  unfold sectorLift
  rw [LinearMap.smul_apply,map_smul,LinearEquiv.coe_coe,phase_coord,smul_smul]
  unfold liftPhase
  rw [zpow_add,Units.val_mul,mul_comm]
  rfl

theorem lift_power (j k : ℕ) (x : triple.carrier) (v : FockSpace) :
    coordEα triple x ((sectorLift j ^ k) v) = liftPhase j x ^ k • coordEα triple x v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',End.mul_apply,lift_coord,ih,smul_smul,pow_succ']

private theorem period : orderOf zeta = 30 :=
  (orderOf_injective torus torus_injective zeta).symm.trans shift_period

theorem lift_period (j : ℕ) : sectorLift j ^ 30 = 1 := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply eq_zero_of_coordEα
  intro x
  have z : zeta ^ (30 : ℕ) = 1 := period ▸ pow_orderOf_eq_one zeta
  have t : liftPhase j x ^ 30 = 1 := by
    unfold liftPhase
    rw [← Units.val_pow_eq_pow_val,← zpow_natCast (zeta ^ _),← zpow_mul,mul_comm,zpow_mul,
      zpow_natCast,z,one_zpow,Units.val_one]
  rw [map_sub,lift_power,t,one_smul,End.one_apply,sub_self]

theorem lift_one (j : ℕ) (x : triple.carrier) : liftPhase j x = 1 ↔ glue x j := by
  unfold liftPhase glue
  rw [← Units.val_one (α := ℂ),Units.val_inj,← orderOf_dvd_iff_zpow_eq_one,period]
  rfl

def glued (j : ℕ) : Submodule ℂ FockSpace :=
  ⨅ x, ⨅ (_ : ¬ glue x j), LinearMap.ker (coordEα triple x)

theorem mem_glued (j : ℕ) (v : FockSpace) :
    v ∈ glued j ↔ ∀ x, ¬ glue x j → coordEα triple x v = 0 := by
  simp only [glued,Submodule.mem_iInf,LinearMap.mem_ker]

theorem lift_fixed (j : ℕ) (v : FockSpace) : v ∈ glued j ↔ sectorLift j v = v := by
  rw [mem_glued]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply eq_zero_of_coordEα
    intro x
    rw [map_sub,lift_coord]
    by_cases g : glue x j
    · rw [(lift_one j x).mpr g,one_smul,sub_self]
    rw [h x g,smul_zero,sub_self]
  · intro h x ng
    have t := lift_coord j x v
    rw [h] at t
    have z : (liftPhase j x - 1) • coordEα triple x v = 0 := by
      rw [sub_smul,one_smul,← t,sub_self]
    exact (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (mt (lift_one j x).mp ng))

theorem lift_rotation {i : ℕ} (hi : i ≤ 30) (x : triple.carrier) (d : ℕ) :
    liftPhase (30-i) x ^ i =
      Complex.exp (-(2 * Real.pi * Complex.I * ((ticks (30-i) x d : ℂ) / 30))) := by
  let j := 30-i
  let k := F diagonal x + 31 * (j : ℤ)
  have eq : k * (i : ℤ) = -(ticks j x d) + (30 : ℤ) * (F x x / 2 + d + k) := by
    have e : (i : ℤ) = 30 - j := by dsimp [j]; omega
    rw [e]
    unfold ticks k
    ring
  have a : zeta ^ (k * (i : ℤ)) = zeta ^ (-(ticks j x d)) := by
    rw [eq,zpow_add,zpow_mul,show zeta ^ (30:ℤ) = 1 by
      exact orderOf_dvd_iff_zpow_eq_one.mp (by rw [period]; norm_num),one_zpow,mul_one]
  change ((zeta ^ k : ℂˣ) : ℂ) ^ i = _
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast (zeta ^ k),← zpow_mul,a,Units.val_zpow_eq_zpow_val]
  change Complex.exp (2 * Real.pi * Complex.I / (↑(30:ℕ) : ℂ)) ^ (-(ticks j x d)) = _
  rw [← Complex.exp_int_mul]
  push_cast
  congr 1
  dsimp [j]
  ring

/-- Only support in the indicated momentum and oscillator degrees is
needed to read the lift on an entire weight space, including collisions. -/
def WeightSupport (j : ℕ) (weight : ℂ → Submodule ℂ FockSpace) : Prop :=
  ∀ w v, v ∈ weight w → ∀ x, coordEα triple x v ≠ 0 →
    ∃ d, w = (ticks j x d : ℂ) / 30

theorem rotation_on_weight {i : ℕ} (hi : i ≤ 30) {weight : ℂ → Submodule ℂ FockSpace}
    (supp : WeightSupport (30-i) weight) (w v) (hv : v ∈ weight w) :
    (sectorLift (30-i) ^ i) v = Complex.exp (-(2 * Real.pi * Complex.I * w)) • v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_coordEα
  intro x
  rw [map_sub,map_smul,lift_power]
  by_cases e : coordEα triple x v = 0
  · rw [e,smul_zero,smul_zero,sub_self]
  obtain ⟨d,rfl⟩ := supp w v hv x e
  rw [lift_rotation hi,sub_self]

#print axioms lift_fixed
#print axioms rotation_on_weight
end MonsterRoute.Neighbour
