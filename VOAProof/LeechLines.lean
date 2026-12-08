import GradedZhu
import VOA.Classification.COne.PlusUnitaryReduce
import VOA.Moonshine.SigmaTopFrame

/-! Restrict the lattice map along an integral line to the two
inversion-fixed algebras. Track the conformal and exponential states
with their actual normalizations, including the cocycle correction. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen Triplet VOA.IntegralLattice VOA.Moonshine SigmaTop
open VOA.Classification.COne PlusC2 PlusUnitary HeisenbergN

set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem omega_sum (K : VOA.IntegralLattice) (e : K.Even) (p : K.PosDef) :
    omegaLatGen K = ∑ i, (1/2 : ℂ) • quadSt K e p i i := by
  rw [omegaLatGen,ωN,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ωNa,map_smul,quadSt_eq,mul_one,oscN_neg_one_sq_vacuumN,pow_two]
  rfl

variable (m : ℕ) (hm : 1 ≤ m) (a : leech.carrier)

private theorem line_omega :
    quadH (latP m) (latP_even m) (latP_posDef m hm) (alphaP m) (alphaP m) =
      (4*(m : ℂ)) • omegaLatGen (latP m) := by
  let t : Fin (rank (latP m)) := ⟨0,by rw [rank_latP]; decide⟩
  have uniq (i : Fin (rank (latP m))) : i = t := by
    apply Fin.ext
    have h := lt_of_lt_of_eq i.isLt (rank_latP m)
    change i.val = 0
    omega
  have one {B : Type} [AddCommMonoid B] (f : Fin (rank (latP m)) → B) :
      ∑ i, f i = f t := Finset.sum_eq_single_of_mem t (Finset.mem_univ _)
        (fun i _ ne => (ne (uniq i)).elim)
  have c := sum_chargeCoord (latP m) (latP_posDef m hm) (alphaP m) (alphaP m)
  rw [one,show (latP m).form (alphaP m) (alphaP m) = 2 * (m : ℤ) by
    simpa [alphaP] using latP_form m 1 1] at c
  push_cast at c
  rw [quadH,hSt_eq_sum,one,hgen_eq_word,PreVertexAlgebra.smul_smul_left,
    PreVertexAlgebra.smul_smul_right,smul_smul,c,
    omega_sum (latP m) (latP_even m) (latP_posDef m hm),one,smul_smul]
  congr 1
  ring

def line : (latP m).carrier →ₗ[ℤ] leech.carrier :=
  (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight a

theorem line_one : line m a (alphaP m) = a := one_smul ℤ _

variable (ha : leech.form a a = 2 * (m : ℤ))
include ha in
theorem isometric_line (r s : (latP m).carrier) :
    leech.form (line m a r) (line m a s) = (latP m).form r s := by
  revert r s
  change ∀ r s : ℤ, leech.form (r • a) (s • a) = (latP m).form r s
  intro r s
  refine Eq.trans ?_ (latP_form m r s).symm
  simp only [map_smul,LinearMap.smul_apply,ha,smul_eq_mul]
  ring

def plusLine : VP m hm →ₗ[ℂ] VPlus :=
  ((latMorph (latP m) leech (line m a)).comp (VP m hm).subtype).codRestrict _ (by
    intro x
    apply (mem_leechVOAPlus_iff _).mpr
    change thetaLat leech (latMorph _ _ _ x.val) = latMorph _ _ _ x.val
    rw [← latMorph_thetaLat,(mem_VP_iff m hm _).mp x.property])

def gradedLine (ha : leech.form a a = 2 * (m : ℤ)) :
    GradedMap (V2mPlus m hm) leechVOAPlus where
  f := plusLine m hm a
  hom := by
    have h := latMorph_isVOAHom (latP m) leech (line m a) (latP_posDef m hm)
      leech_posDef (isometric_line m a ha) (latP_even m) leech_even
    exact ⟨Subtype.ext h.map_vacuum,fun x n y => Subtype.ext (h.map_smul x.val n y.val)⟩
  energy x := Subtype.ext (lattice_energy (latP m) leech (latP_even m) leech_even
    (latP_posDef m hm) leech_posDef _ (isometric_line m a ha) x.val)

include ha in
theorem plusLine_omega :
    (dV a a : VPlus) = (4*(m : ℂ)) • plusLine m hm a (V2mPlus m hm).conformalVector := by
  have h := latMorph_isVOAHom (latP m) leech (line m a) (latP_posDef m hm)
    leech_posDef (isometric_line m a ha) (latP_even m) leech_even
  apply Subtype.ext
  change quadH leech leech_even leech_posDef a a =
    (4*(m : ℂ)) • latMorph (latP m) leech (line m a) (omegaLatGen (latP m))
  rw [← map_smul,← line_omega m hm,quadH,quadH,h.map_smul,latMorph,
    latMorphC_hSt _ _ _ _ (latCob_zero _ _ _) (latP_posDef m hm),line_one]

theorem plusLine_exp :
    plusLine m hm a (EP m hm) =
      latCob (latP m) leech (line m a) (alphaP m) • frameX0P a := by
  apply Subtype.ext
  change latMorph (latP m) leech (line m a)
    (latChargeGen (latP m) (alphaP m) + latChargeGen (latP m) (-(alphaP m))) =
      _ • frameX0 a
  rw [map_add,latMorph,latMorphC_latChargeGen,latMorphC_latChargeGen,
    latCob_neg,map_neg,line_one,frameX0,smul_add]

#print axioms gradedLine
#print axioms plusLine_omega
#print axioms plusLine_exp
end MonsterRoute.Canonical.ZhuTest
