import TwistRelation
import MoonshineStep
import ShiftIdentity

/-! At the bottom of any inversion twist, every oscillator descendant
of a fixed charge acts by a scalar multiple of the bare charge. The
argument works simultaneously on several modules. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.LatGen VOA.Moonshine VOA.IntegralLattice HeisenbergN Module
open scoped TensorProduct
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
local notation "L" => leech
local notation "V" => leechVOA
local notation "e" => latChargeGen leech
local notation "bigr" => bigradα leech
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "word" => wordStateLatGen leech
local notation "deg" => wordDegLatGen leech

theorem block_product {a b : leech.carrier} {s t : ℤ} {u v}
    (hu : u ∈ bigr (s,a)) (hv : v ∈ bigr (t,b)) (n : ℤ) :
    (V).smul u n v ∈ bigr (s+wt a+(t+wt b)-n-1-wt (a+b),a+b) := by
  apply Triplet.mem_bigradα_of_grading_of_charge
  · exact YfullGen_grading_mode L leech_even leech_posDef u
      (bigradα_le_gradingLatGen L s a hu) v (bigradα_le_gradingLatGen L t b hv) n
  · exact YfullGen_shiftsCharge L leech_even leech_posDef a
      (bigradα_le_chargeSec L s a hu) b (-n-1) v (bigradα_le_chargeSec L t b hv)

theorem bare (a : leech.carrier) : e a ∈ bigr (0,a) :=
  Submodule.mem_map_of_mem ((gradingZN_zero_eq_span_vacuum _).symm ▸
    (Submodule.mem_span_singleton_self (vacuumN (rank L))))

abbrev Letter := ℕ × Fin (rank L)
def boson (i : Letter) := word [(0,i.2)] 0

theorem boson_block (i) : boson i ∈ bigr (1,0) := by
  refine ⟨MvPolynomial.X (0,i.2),?_,?_⟩
  · change _ ∈ gradingZN (rank L) 1
    rw [gradingZN_of_nonneg (by norm_num)]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ weightFnN ((0:ℕ),i.2)
  · rw [boson,mkEα_apply,wordStateLatGen_eq,wordStateN_cons,wordStateN_nil,mul_one]

theorem boson_grade (i) : boson i ∈ (V).grading 1 := by
  have h := bigradα_le_gradingLatGen L 1 0 (boson_block i)
  rw [halfNorm_zero,add_zero] at h
  exact h

theorem cons_mode (i : Letter) (l) (a) :
    word (i::l) a = (V).smul (boson i) (-i.1-1) (word l a) := by
  change _ = mode (YfullGen L leech_even leech_posDef (word [(0,i.2)] 0)) _ _
  rw [YfullGen_word,BgA.YwordLatGen_singleton,genFieldLatGen_zero,mode_apply,
    show -(-(i.1:ℤ)-1)-1 = (i.1:ℤ) by omega,alphaLatGen_apply,
    ite_eq_right (by omega),add_zero,wordStateLatGen_cons]

theorem word_block (l) (a) : word l a ∈ bigr (deg l a - wt a,a) := by
  induction l with
  | nil => simpa using bare a
  | cons i l ih =>
    have h := block_product (boson_block i) ih (-i.1-1)
    rw [zero_add,halfNorm_zero] at h
    rw [cons_mode,wordDegLatGen_cons]
    convert h using 2; congr 1; ring

theorem word_grade (l) (a) : word l a ∈ (V).grading (deg l a) := by
  have h := bigradα_le_gradingLatGen L _ _ (word_block l a)
  rw [sub_add_cancel] at h
  exact h

theorem by_word {s a} (S : Submodule ℂ (LatModuleGen L))
    (step : ∀ l, deg l a = s + wt a → word l a ∈ S) : bigr (s,a) ≤ S := by
  by_cases hs : s < 0
  · rw [bigradα_eq_bot_of_neg L a hs]; exact bot_le
  rintro _ ⟨p,hp,rfl⟩
  change p ∈ gradingZN (rank L) s at hp
  rw [gradingZN_of_nonneg (by omega),mem_gradingWN] at hp
  rw [mkEα_apply,← MvPolynomial.support_sum_monomial_coeff p,TensorProduct.sum_tmul]
  refine S.sum_mem fun m hm => ?_
  have t := step (monoWordN m) (by
    rw [wordDegLatGen_monoWordN,hp (MvPolynomial.mem_support_iff.mp hm)]
    omega)
  rw [wordStateLatGen_eq,wordStateN_monoWordN] at t
  simpa only [TensorProduct.smul_tmul',MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
    using S.smul_mem (p.coeff m) t

variable {N : Type} [AddCommGroup N] [Module ℂ N]

theorem Relation.charge {Z : ℤ → LatModuleGen L →ₗ[ℂ] N} (h : Relation leechTheta Z)
    (a : leech.carrier) (S : Submodule ℂ N) (ground : Z (wt a) (e a) ∈ S)
    (s : ℤ) : bigr (s,a) ≤ S.comap (Z (s+wt a)) := by
  induction s using WellFounded.induction (measure Int.toNat).wf with
  | h s ih =>
    apply by_word
    intro l hl
    change Z _ _ ∈ S
    rw [← hl]
    cases l with
    | nil => exact ground
    | cons i l =>
      rw [cons_mode,wordDegLatGen_cons,show (i.1:ℤ)+1+deg l a =
        1+deg l a-(-(i.1:ℤ)-1)-1 by omega]
      apply h.reduce (boson_grade i) (word_grade l a)
        (inversion_on_currents ⟨_,boson_grade i⟩) (by omega)
      intro j hj
      have t := block_product (boson_block i) (word_block l a) (-i.1-1+j)
      rw [halfNorm_zero,zero_add] at t
      rw [wordDegLatGen_cons] at hl
      have lo : wt a ≤ deg l a := by rw [wordDegLatGen_eq_sum]; omega
      have m : (V).smul (boson i) (-i.1-1+j) (word l a) ∈ bigr (s-j,a) := by
        convert t using 2; congr 1; omega
      rw [show 1+deg l a-(-(i.1:ℤ)-1)-1-j = s-j+wt a by omega]
      exact ih (s-j) (show (s-j).toNat < s.toNat by omega) m

#print axioms Relation.charge
end MonsterRoute.Twist
