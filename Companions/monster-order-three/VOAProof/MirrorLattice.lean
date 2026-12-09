import MirrorOscillator
import VOA.Classification.COne.LatticeNice
import VOA.Classification.COne.DongMasonCOne
import VOA.Classification.COne.LatticeStronglyRational

/-! The actual rank-one lattice modules in LeanVOA. Scale the unit
boson so its zero mode measures integer charge. The positive modes
differentiate the oscillator variables with a fixed nonzero factor. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Lattice
open VOA VOA.IntegralLattice VOA.LatGen VOA.LatGen.Triplet HeisenbergN MvPolynomial
open VOA.Classification.COne VOA.Classification.COne.LatMod
open Oscillators Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ) (hn : 1 ≤ n)

abbrev Lat := LatModuleGen (latP n)
def scale := chargeCoord (latP n) (1 : ℤ) (a0 n)
def current : Lat n := scale n • hb n

include hn in
theorem scale_sq : scale n * scale n = 2*(n:ℂ) := chargeCoord_sq_rankOne hn

theorem current_grade : current n ∈ (V2m n hn).grading 1 :=
  Submodule.smul_mem _ _ (hb_mem_grading n hn)

theorem stress : (V2m n hn).conformalVector =
    (1/(4*(n:ℂ))) • (V2m n hn).smul (current n) (-1) (current n) := by
  rw [V2m_conformal_eq_omegaH,DMCOne.omegaH,current,
    PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_right,smul_smul (scale n) (scale n),scale_sq n hn,smul_smul]
  congr 1
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  norm_num

def letter : Letter ≃ ℕ × Fin (rank (latP n)) where
  toFun i := (Equiv.boolProdNatEquivNat i,a0 n)
  invFun j := Equiv.boolProdNatEquivNat.symm j.1
  left_inv i := Equiv.boolProdNatEquivNat.symm_apply_apply i
  right_inv j := by
    apply Prod.ext
    · exact Equiv.boolProdNatEquivNat.apply_symm_apply _
    apply Fin.ext
    have a := (a0 n).isLt
    have b := j.2.isLt
    have e := rank_latP n
    change (a0 n).val = j.2.val
    omega

def powers := Finsupp.domCongr (M := ℕ) (letter n)

theorem powers_at (w : Word) (i : Letter) : powers n w (letter n i) = w i := by
  simp [powers,Finsupp.domCongr]

theorem powers_lower (w : Word) (i : Letter) :
    powers n (w-step i) = powers n w - Finsupp.single (letter n i) 1 := by
  ext j
  obtain ⟨k,rfl⟩ := (letter n).surjective j
  rw [powers_at,Finsupp.tsub_apply,Finsupp.tsub_apply,powers_at]
  simp [step,Finsupp.single_apply]

def mon (w : Word) : FockN (rank (latP n)) := monomial (powers n w) 1
def atom (r : ℤ) (w : Word) := latStateGen (latP n) (mon n w) r

theorem atom_zero (j r : ℤ) (w : Word) :
    mode ((latticeModule n hn j).YM (current n)) 0 (atom n r w) =
      (2*(n:ℂ)*r+j) • atom n r w := by
  rw [current,← hVec_eq_hb,map_smul,mode_smul,LinearMap.smul_apply,atom,
      latticeModule_zeroMode,smul_smul,mul_comm (scale n),scale,chi_mul n hn]

theorem diff (w : Word) (i : Letter) :
    pderiv (letter n i) (mon n w) = (w i : ℂ) • mon n (w-step i) := by
  rw [mon,mon,pderiv_monomial,powers_at,powers_lower,← map_smul,smul_eq_mul,one_mul,mul_one]

theorem atom_pos (j r : ℤ) (w : Word) (i : Letter) :
    mode ((latticeModule n hn j).YM (current n)) (frequency i) (atom n r w) =
      (scale n * (frequency i:ℂ) * (w i:ℂ)) • atom n r (w-step i) := by
  have p : (0:ℤ) < frequency i := by exact_mod_cast frequency_pos i
  rw [current,← hVec_eq_hb,map_smul,mode_smul,LinearMap.smul_apply,atom,atom,
    latticeModule_hVec_mode,ite_eq_right p.ne',add_zero,oscN_apply_pos _ _ _ p,one_smul,
    Int.cast_natCast,
    show ((frequency i:ℤ)-1).toNat = Equiv.boolProdNatEquivNat i by unfold frequency;omega]
  change scale n • latStateGen _ ((frequency i:ℂ) • pderiv (letter n i) (mon n w)) r = _
  rw [diff,latStateGen_csmulZ,latStateGen_csmulZ,smul_smul,smul_smul]

def coord (r : ℤ) (w : Word) : Lat n →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (powers n w)).comp (coordEα (latP n) r)

theorem coord_atom (r s : ℤ) (w v : Word) :
    coord n r w (atom n s v) = if r = s ∧ w = v then 1 else 0 := by
  change lcoeff ℂ (powers n w) (coordEα (latP n) r (mon n v ⊗ₜ[ℂ] eGen (latP n) s)) = _
  rw [coordEα_apply]
  by_cases e : r = s
  · subst s
    rw [ite_eq_left (show (r : (latP n).carrier) = r from rfl)]
    rw [lcoeff_apply,mon,coeff_monomial]
    simp [(powers n).injective.eq_iff,eq_comm]
  rw [ite_eq_right (show (r : (latP n).carrier) ≠ s from e),map_zero]
  simp [e]

theorem atom_span (P : Submodule ℂ (Lat n)) (h : ∀ r w, atom n r w ∈ P) : P = ⊤ := by
  apply top_unique
  rw [← latStateGen_span (latP n),Submodule.span_le]
  rintro _ ⟨⟨p,r⟩,rfl⟩
  change latStateGen (latP n) p (r : ℤ) ∈ P
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    unfold latStateGen at *
    rw [TensorProduct.add_tmul]
    exact P.add_mem hp hq
  | monomial m c =>
    obtain ⟨w,rfl⟩ := (powers n).surjective m
    have e : monomial (powers n w) c = c • mon n w := by
      rw [mon,← map_smul,smul_eq_mul,mul_one]
    rw [e,latStateGen_csmulZ]
    exact P.smul_mem _ (h _ _)

#print axioms stress
#print axioms atom_pos
#print axioms atom_span
end MonsterRoute.Reflection.Single.Lattice
end
