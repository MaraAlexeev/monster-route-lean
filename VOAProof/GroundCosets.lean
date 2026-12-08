import GroundWords
import VOA.Moonshine.LatticeMorphRigid

/-! Two charges congruent modulo twice the lattice have proportional
ground actions. Compare the two terms of an odd exponential at the
first index of the shorter output charge. All later terms on that side
vanish. The other side stays on a single line by oscillator reduction. -/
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

variable {N : Type} [AddCommGroup N] [Module ℂ N]
  {Z : ℤ → LatModuleGen L →ₗ[ℂ] N}

abbrev groundValue (Z : ℤ → LatModuleGen L →ₗ[ℂ] N) (a : leech.carrier) :=
  Z (wt a) (e a)

theorem bare_grade (a) : e a ∈ (V).grading (wt a) := word_grade [] a

theorem Relation.bare_mode (h : Relation leechTheta Z) (a b) (n : ℤ)
    (S : Submodule ℂ N) (mem : groundValue Z (a+b) ∈ S) :
    Z (wt a+wt b-n-1) ((V).smul (e a) n (e b)) ∈ S := by
  have t := block_product (bare a) (bare b) n
  simp only [zero_add] at t
  have m := h.charge _ S mem _ t
  rw [sub_add_cancel] at m
  exact m

theorem above_bare (a b) (n : ℤ) (hi : -(leech.form a b)-1 < n) :
    (V).smul (e a) n (e b) = 0 := by
  have t := block_product (bare a) (bare b) n
  rw [bigradα_eq_bot_of_neg L _ (by rw [halfNorm_add L leech_even]; omega),Submodule.mem_bot] at t
  exact t

theorem Relation.shorter (h : Relation leechTheta Z) (a b)
    (sign : leech.form a b ≤ 0) (S : Submodule ℂ N)
    (mem : groundValue Z (a+b) ∈ S) : groundValue Z (-a+b) ∈ S := by
  let l := leech.form a b - 1
  have grade : e a - e (-a) ∈ (V).grading (wt a) :=
    Submodule.sub_mem _ (bare_grade a) (by simpa only [halfNorm_neg] using bare_grade (-a))
  have odd : leechTheta (e a - e (-a)) = -(e a - e (-a)) := by
    rw [map_sub,neg_sub]
    exact congrArg₂ (· - ·) (thetaLat_latChargeGen L a)
      ((thetaLat_latChargeGen L (-a)).trans (by rw [neg_neg]))
  have split_mode (n : ℤ) : (V).smul (e a - e (-a)) n (e b) =
      (V).smul (e a) n (e b) - (V).smul (e (-a)) n (e b) := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ (e (-a)),(V).smul_add_left,
      (V).smul_smul_left,neg_one_smul,sub_eq_add_neg]
  have t := h.reduce grade (bare_grade b) odd (show l < 0 by unfold l; omega) S (by
    intro i hi
    rw [split_mode,above_bare (-a) b _ (by rw [map_neg,LinearMap.neg_apply]; unfold l; omega),
      sub_zero,show wt a+wt b-l-1-i = wt a+wt b-(l+i)-1 by ring]
    exact h.bare_mode _ _ _ S mem)
  rw [split_mode,map_sub] at t
  have m := S.sub_mem (h.bare_mode _ _ l S mem) t
  rw [sub_sub_cancel] at m
  have deg_eq : wt a+wt b-l-1 = wt (-a+b) := by
    rw [halfNorm_add L leech_even,halfNorm_neg,map_neg,LinearMap.neg_apply]
    unfold l; ring
  have lead : (V).smul (e (-a)) l (e b) = leech.latticeCocycle (-a) b • e (-a+b) := by
    rw [show l = -(leech.form (-a) b)-1 by rw [map_neg,LinearMap.neg_apply,neg_neg]]
    exact smul_latChargeGen L leech_even leech_posDef _ _
  rw [deg_eq,lead,map_smul] at m
  exact (S.smul_mem_iff (VOA.LatGen.latticeCocycle_ne_zero L _ _)).mp m

theorem Relation.same_coset (h : Relation leechTheta Z)
    (nz : ∀ a, groundValue Z a ≠ 0) (a b) :
    groundValue Z (-a+b) ∈ ℂ ∙ groundValue Z (a+b) := by
  rcases le_total (leech.form a b) 0 with s | s
  · exact h.shorter a b s _ (Submodule.mem_span_singleton_self _)
  · have t := h.shorter (-a) b (by rw [map_neg,LinearMap.neg_apply]; omega)
      _ (Submodule.mem_span_singleton_self _)
    rw [neg_neg,Submodule.mem_span_singleton] at t
    obtain ⟨c,hc⟩ := t
    have nc : c ≠ 0 := fun z => nz _ (hc.symm.trans (by rw [z,zero_smul]))
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ nc]⟩

#print axioms Relation.same_coset
end MonsterRoute.Twist
