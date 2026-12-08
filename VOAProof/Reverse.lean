import Transport
import Isometry
import Sectors

/-! The two lattice VOAs share the entire fixed algebra on both sides. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.Moonshine VOA.LatGen VOA.CartanLattices
set_option maxHeartbeats 800000

theorem char_on_image (L M : VOA.IntegralLattice.{0}) (i : L.carrier →ₗ[ℤ] M.carrier)
    (pd : M.PosDef) (d : M.carrier →+ Additive ℂˣ)
    (triv : ∀ a, charVal M d (i a) = 1) (x : LatModuleGen L) :
    charLat M d (latMorph L M i x) = latMorph L M i x := by
  suffices (charLat M d).comp (latMorph L M i) = latMorph L M i from LinearMap.congr_fun this x
  refine LinearMap.ext_on_range (latStateGen_span L) fun ⟨p,a⟩ => ?_
  rw [LinearMap.comp_apply,latMorph_latStateGen,map_smul,charLat_latStateGen _ _ pd,triv,one_smul]

theorem left_fixed (x : LatModuleGen common) : principalShift (left.f x) = left.f x :=
  char_on_image common triple K.subtype (copies_pos e8_posDef 3) (phase zeta)
    (fun a => (phase_one _).mpr a.property) x

def inCommon := left.factor (forgetFixed principalShift) in_left

theorem common_onto : Function.Surjective inCommon.f := by
  intro x
  refine ⟨⟨left.f x,fixed_mem _ (left_fixed x)⟩,left.inj ?_⟩
  exact left.factor_apply (forgetFixed principalShift) in_left _

def dualPhase : lattice.carrier →+ Additive ℂˣ where
  toFun v := Additive.ofMul (zeta ^ F (v : N).val testRoot)
  map_zero' := by change Additive.ofMul (zeta ^ F 0 testRoot) = 0; simp
  map_add' x y := by
    change Additive.ofMul (zeta ^ F ((x : N).val + (y : N).val) testRoot) = _
    rw [map_add,LinearMap.add_apply,zpow_add]; rfl

def dualShift : Aut shiftedVOA := charAut lattice dualPhase even pos

theorem dual_one (v : N) : charVal lattice dualPhase v = 1 ↔ degree v = 0 := by
  have z : orderOf zeta = 30 := (orderOf_injective torus torus_injective zeta).symm.trans shift_period
  change ((zeta ^ F v.val testRoot : ℂˣ) : ℂ) = 1 ↔ (F v.val testRoot : ZMod 30) = 0
  have h : ((zeta ^ F v.val testRoot : ℂˣ) : ℂ) = 1 ↔ zeta ^ F v.val testRoot = 1 :=
    ⟨fun h => Units.ext h,fun e => by rw [e,Units.val_one]⟩
  rw [h,← orderOf_dvd_iff_zpow_eq_one,z,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem dual_power (p) (a : lattice.carrier) (n : ℕ) :
    (dualShift ^ n) (latStateGen lattice p a) =
      charVal lattice dualPhase (n • a) • latStateGen lattice p a := by
  induction n with
  | zero => rw [pow_zero,zero_smul,charVal_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',add_smul,one_smul,charVal_add]
    change dualShift ((dualShift ^ n) _) = _
    rw [ih,map_smul,← smul_smul]
    exact congrArg (_ • ·) (charLat_latStateGen lattice dualPhase pos _ a)

theorem dual_order : orderOf dualShift = 30 := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Aut.ext
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on_range (latStateGen_span lattice) fun ⟨p,a⟩ => ?_
    have h (v : N) : degree ((30:ℕ) • v) = 0 := by
      rw [map_nsmul,nsmul_eq_mul,show ((30:ℕ) : ZMod 30) = 0 by decide,zero_mul]
    have t : charVal lattice dualPhase ((30:ℕ) • a) = 1 := (dual_one _).mpr (h a)
    exact (dual_power p a 30).trans (by rw [t,one_smul]; rfl)
  · obtain ⟨a,ha⟩ := all_sectors 1
    have t := dual_power 1 a (orderOf dualShift)
    rw [pow_orderOf_eq_one] at t
    have e := (dual_one _).mp (smul_left_injective ℂ (state_ne lattice one_ne_zero a)
      (t.symm.trans (one_smul ℂ _).symm))
    change degree ((orderOf dualShift : ℕ) • a) = 0 at e
    rw [map_nsmul,ha,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at e
    exact e

theorem dual_coord (a : lattice.carrier) (v : LatModuleGen lattice) :
    coordEα lattice a (dualShift v) = charVal lattice dualPhase a • coordEα lattice a v := by
  classical
  suffices (coordEα lattice a).comp (charLat lattice dualPhase) =
      charVal lattice dualPhase a • coordEα lattice a from LinearMap.congr_fun this v
  refine LinearMap.ext_on_range (latStateGen_span lattice) fun ⟨p,b⟩ => ?_
  rw [LinearMap.comp_apply,charLat_latStateGen _ _ pos,map_smul,LinearMap.smul_apply]
  unfold latStateGen
  rw [coordEα_apply]
  split
  · subst a; rfl
  · simp

theorem dual_fixed (x : LatModuleGen lattice) :
    dualShift x = x ↔ x ∈ LinearMap.range right.f := by
  have eq (a : N) : charVal lattice dualPhase a = 1 ↔ a ∈ LinearMap.range intoShift := by
    rw [dual_one,← kernel,LinearMap.mem_ker]
  constructor
  · intro h
    apply (mem_range_latMorph_iff common lattice intoShift common_pos pos into_iso
      (common_rank.trans ((show triple.rank = 24 from e8_power_rank 3).trans rank.symm)) x).mpr
    intro a ha
    have t := dual_coord a x
    rw [h] at t
    by_contra ne
    exact ha ((eq a).mp (smul_left_injective ℂ ne (t.symm.trans (one_smul ℂ _).symm)))
  · rintro ⟨y,rfl⟩
    exact char_on_image common lattice intoShift pos dualPhase
      (fun a => (eq _).mpr ⟨a,rfl⟩) y

def leechDual : Aut leechVOA := intoLeech.push voa_bijective dualShift

theorem leech_dual_order : orderOf leechDual = 30 :=
  (intoLeech.push_order voa_bijective dualShift).trans dual_order

theorem leech_dual_fixed (x) : leechDual x = x ↔ x ∈ LinearMap.range shiftEmbedding.f := by
  obtain ⟨v,rfl⟩ := voa_bijective.2 x
  rw [leechDual,Inclusion.push_apply,intoLeech.inj.eq_iff,dual_fixed]
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨u,rfl⟩ := common_onto a
    exact ⟨u,rfl⟩
  · rintro ⟨u,h⟩
    exact ⟨inCommon.f u,intoLeech.inj h⟩

#print axioms leech_dual_order
#print axioms leech_dual_fixed
end MonsterRoute.Neighbour
