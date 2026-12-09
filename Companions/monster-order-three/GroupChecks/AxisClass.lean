import CFSG.Monster.Existence.Simple
import CFSG.Monster.B.Cbar.AxisCentral
import CFSG.Monster.B.Cbar.GenData
import MoonshineCFSG.MoonshineCNSymmetryFinalAudit
import Lean

set_option maxHeartbeats 800000
set_option Elab.async false

/-! # The rational Monster from a single axis class

This independent target uses the Route A copies. The outstanding hypothesis is
that the spectral sign of every rational conjugate of one explicit axis lifts
to a conformal automorphism. No order or generation equality is assumed.
-/

namespace MonsterRoute.AxisClass
noncomputable section

open VOA VOA.Moonshine VOA.Moonshine.AutMonster
open VOA.Moonshine.MonsterGriess VOA.Moonshine.MonsterAction
open VOA.Moonshine.GriessDictionary
open CFSG.Monster.B.Short

open Group Subgroup in
theorem all_of_conjugates {G : Type*} [Group G] [IsSimpleGroup G]
    {t : G} (ht : t ≠ 1) (S : Subgroup G)
    (h : ∀ g : G, g * t * g⁻¹ ∈ S) (u : G) : u ∈ S := by
  have htop : normalClosure ({t} : Set G) = ⊤ := by
    apply normalClosure_normal.eq_bot_or_eq_top.resolve_left
    intro he
    have hm : t ∈ normalClosure ({t} : Set G) := subset_normalClosure (Set.mem_singleton t)
    rw [he, mem_bot] at hm
    exact ht hm
  have hle : normalClosure ({t} : Set G) ≤ S := by
    apply (closure_le S).mpr
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_conjugatesOfSet_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp hxy
    exact h g
  apply hle
  rw [htop]
  exact mem_top u

theorem all_of_identification {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    {t : G} (ht : t ≠ 1) (e : G ≃* H) (S : Subgroup H)
    (h : ∀ x : G, e (x * t * x⁻¹) ∈ S) (u : H) : u ∈ S := by
  obtain ⟨y, rfl⟩ := e.surjective u
  exact all_of_conjugates ht (S.comap e.toMonoidHom) h y

/- The large product definitions agree by reduction. As in the upstream bridge,
let the kernel check the reflexivity term directly. This avoids duplicating
the expensive unfolding in the elaborator. -/
open Lean Meta Elab Tactic in
theorem sameGroup : CFSG.Monster.Griess.AutO = AutO := by
  run_tac
    let goal ← getMainGoal
    let lhs := (← goal.getType).getAppArgs[1]!
    goal.assign (← mkEqRefl lhs)

open Lean Meta Elab Tactic in
theorem sameProduct : CFSG.Monster.Griess.gmul = gmul := by
  run_tac
    let goal ← getMainGoal
    let lhs := (← goal.getType).getAppArgs[1]!
    goal.assign (← mkEqRefl lhs)

open Lean Meta Elab Tactic in
theorem sameForm : CFSG.Monster.Griess.bform = bform := by
  run_tac
    let goal ← getMainGoal
    let lhs := (← goal.getType).getAppArgs[1]!
    goal.assign (← mkEqRefl lhs)

abbrev R := CFSG.Monster.Griess.AutO
abbrev W := VnatVOA.grading 2

def identify : R ≃* AutO := MulEquiv.subgroupCongr sameGroup

def t : R := ⟨tStar, CFSG.Monster.Generated.Gmat_le_AutO tStar_mem_Gmat⟩

theorem t_ne : t ≠ 1 := by
  intro h
  exact CFSG.Monster.B.tStar_ne_one (congrArg Subtype.val h)

/-- Lifting all conjugates already suffices for the exact project target. -/
theorem monster_of_conjugates
    (h : ∀ g : R, IsVnatLiftable (identify (g * t * g⁻¹))) :
    Nonempty (MonsterGriess.AutO ≃* Aut VnatVOA) := by
  let _ : IsSimpleGroup R := CFSG.Monster.Existence.isSimpleGroup_MGriess
  have hall : ∀ g : AutO, IsVnatLiftable g := fun g =>
    mem_liftableSubgroup.mp (all_of_identification t_ne identify liftableSubgroup
      (fun x => mem_liftableSubgroup.mpr (h x)) g)
  obtain ⟨f⟩ := autVnat_mulEquiv_autO_of_liftable_of_rational hall
    ConwayNorton.autVnat_rational
  exact ⟨f.symm⟩

def rationalAxis (g : R) : SpaceB := g.val aStar

/-- The normalized proposed Ising vector. -/
def axis (g : R) : W := (1 / 8 : ℂ) • griessNat (rationalAxis g)

theorem axis_normalization (g : R) :
    VnatVOA.griessMul (axis g) (axis g) = (2 : ℂ) • axis g ∧
    SimpleNat.natForm (axis g : Vnat) (axis g : Vnat) = 1 / 4 := by
  have hmul : CFSG.Monster.Griess.gmul (g.val aStar) (g.val aStar) =
      (16 : ℚ) • g.val aStar := by
    rw [← (CFSG.Monster.Griess.mem_AutO.mp g.property).1, aStar,
      CFSG.Monster.Griess.axis_mul_self isShortCoord_rStar, map_smul]
  have hb : CFSG.Monster.Griess.bform (g.val aStar) (g.val aStar) = 8 := by
    rw [(CFSG.Monster.Griess.mem_AutO.mp g.property).2, aStar,
      CFSG.Monster.Griess.bform_axis_self isShortCoord_rStar]
  rw [sameProduct] at hmul
  rw [sameForm] at hb
  change gmul (rationalAxis g) (rationalAxis g) = (16 : ℚ) • rationalAxis g at hmul
  change bform (rationalAxis g) (rationalAxis g) = 8 at hb
  constructor
  · change ConwayNorton.M8.vnatGriessBilin (axis g) (axis g) = _
    rw [axis, LinearMap.map_smul₂, map_smul, ConwayNorton.M8.vnatGriessBilin_apply,
      ← griessNat_gmul, hmul, griessNat_smul]
    norm_num [smul_smul]
  · rw [axis, Submodule.coe_smul, LinearMap.map_smul₂, map_smul,
      griessNat_form, hb]
    norm_num

/-- The cubic in multiplication by eight times the normalized axis.
Its values on 0, 1/2, 4, 16 respectively are 1, −1, 1, 1. -/
def axisSign (e : W) : W →ₗ[ℂ] W :=
  let X : W →ₗ[ℂ] W := ConwayNorton.M8.vnatGriessBilin ((8 : ℂ) • e)
  let I : W →ₗ[ℂ] W := LinearMap.id
  I + (-(16 / 217) : ℂ) • X.comp
    (X.comp X + (-4 : ℂ) • X + (-16 : ℂ) • (X + (-4 : ℂ) • I))

/-- On an eigenvector the coefficient depends on the normalized eigenvalue. -/
theorem sign_on_eigen (e x : W) (z : ℂ) (h : VnatVOA.griessMul e x = z • x) :
    axisSign e x = (1 - 16 / 217 * (8 * z) * (8 * z - 4) * (8 * z - 16)) • x := by
  let X := ConwayNorton.M8.vnatGriessBilin ((8 : ℂ) • e)
  have hx : X x = (8 * z) • x := by
    unfold X
    rw [LinearMap.map_smul₂, ConwayNorton.M8.vnatGriessBilin_apply, h, smul_smul]
  change x + (-(16 / 217) : ℂ) • X (X (X x) + (-4 : ℂ) • X x +
    (-16 : ℂ) • (X x + (-4 : ℂ) • x)) = _
  simp only [hx, map_smul, smul_smul, ← add_smul]
  conv_lhs => lhs; rw [← one_smul ℂ x]
  rw [← add_smul]
  congr 1
  ring

theorem four_signs (e x : W) :
    (VnatVOA.griessMul e x = (0 : ℂ) • x → axisSign e x = x) ∧
    (VnatVOA.griessMul e x = (1 / 16 : ℂ) • x → axisSign e x = (-1 : ℂ) • x) ∧
    (VnatVOA.griessMul e x = (1 / 2 : ℂ) • x → axisSign e x = x) ∧
    (VnatVOA.griessMul e x = (2 : ℂ) • x → axisSign e x = x) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [sign_on_eigen _ _ _ h] <;> norm_num

def ratSign (a u : SpaceB) : SpaceB :=
  u + (-(16 / 217) : ℚ) • gmul a (gmul a (gmul a u) + (-4 : ℚ) • gmul a u +
    (-16 : ℚ) • (gmul a u + (-4 : ℚ) • u))

theorem ratSign_sub (a u : SpaceB) :
    ratSign a u = u - (16 / 217 : ℚ) •
      gmul a (gmul a (gmul a u) - (4 : ℚ) • gmul a u -
        (16 : ℚ) • (gmul a u - (4 : ℚ) • u)) := by
  have hn (q : ℚ) (v : SpaceB) : (-q) • v = -(q • v) := neg_smul q v
  simp only [ratSign, hn, sub_eq_add_neg]

theorem dictionary (a u : SpaceB) :
    axisSign ((1 / 8 : ℂ) • griessNat a) (griessNat u) = griessNat (ratSign a u) := by
  have h8 : (8 : ℂ) • ((1 / 8 : ℂ) • griessNat a) = griessNat a := by
    norm_num [smul_smul]
  rw [axisSign, h8]
  simp only [ratSign, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, ConwayNorton.M8.vnatGriessBilin_apply,
    map_add, griessNat_smul, griessNat_gmul]
  norm_num

theorem axisSign_apply (a : SpaceB) (u : SpaceB) :
    axisSign ((1 / 8 : ℂ) • griessNat a) (griessNat u) =
      griessNat (tAxis a u) := by
  have h := tAxis_apply a u
  rw [sameProduct] at h
  have h' : ratSign a u = tAxis a u := (ratSign_sub a u).trans h.symm
  exact (dictionary a u).trans (congrArg griessNat h')

/-- Exact equality of operators on the whole complex weight-two space. -/
theorem axisSign_eq (g : R) :
    axisSign (axis g) = (griessConj (identify (g * t * g⁻¹)).val).toLinearMap := by
  apply linearMap_ext_griessNat
  intro u
  rw [axis, axisSign_apply, LinearEquiv.coe_coe, griessConj_griessNat]
  apply congrArg griessNat
  exact LinearMap.congr_fun (CFSG.Monster.B.tAxis_apply_aStar g.property) u

/-- The only remaining hypothesis in this route. -/
def AxisLifts : Prop :=
  ∀ g : R, ∃ f : Aut VnatVOA, (vnatWeightTwoRestrict f).toLinearMap = axisSign (axis g)

theorem lifts_iff : AxisLifts ↔ ∀ g : R, IsVnatLiftable (identify (g * t * g⁻¹)) := by
  constructor
  · intro h g
    obtain ⟨f, hf⟩ := h g
    exact ⟨f, LinearEquiv.toLinearMap_injective (hf.trans (axisSign_eq g))⟩
  · intro h g
    obtain ⟨f, hf⟩ := h g
    exact ⟨f, by rw [hf, axisSign_eq]⟩

theorem monster_group (h : AxisLifts) :
    Nonempty (MonsterGriess.AutO ≃* Aut VnatVOA) :=
  monster_of_conjugates (lifts_iff.mp h)

#print axioms CFSG.Monster.Existence.isSimpleGroup_MGriess
#print axioms CFSG.Monster.B.tAxis_apply_aStar
#print axioms CFSG.Monster.B.tStar_ne_one
#print axioms ConwayNorton.nonempty_autVnat_mulEquiv_liftable
#print axioms sameGroup
#print axioms sameProduct
#print axioms sameForm
#print axioms four_signs
#print axioms monster_of_conjugates
#print axioms axis_normalization
#print axioms axisSign_eq
#print axioms lifts_iff
#print axioms monster_group
#print sameGroup
#print sameProduct
#print sameForm
#print AxisLifts
#check monster_of_conjugates
#check monster_group

end
end MonsterRoute.AxisClass
