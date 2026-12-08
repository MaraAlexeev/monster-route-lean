import RootLines
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie
open LieAlgebra Module
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable (K : VOA.IntegralLattice.{0}) (ev : K.Even) (pd : K.PosDef)
local notation "R" => Root K pd
local notation "V" => V1 K ev pd
local notation "E" => eV K ev pd
local notation "H" => hV K ev pd

open VOA.IntegralLattice
local notation "T" => latticeCartan K ev pd
local notation "opp" => Root.neg K pd

theorem coroot_ne (a : R) : H a ≠ 0 := by
  intro h
  have e := hV_eV K ev pd a a
  rw [h,zero_lie,root_form] at e
  exact eV_ne_zero K ev pd a ((smul_eq_zero.mp e.symm).resolve_left (by norm_num))

theorem permutes_coroots (gen : RootsGenerate K)
    (f : V1 K ev pd ≃ₗ⁅ℂ⁆ V1 K ev pd) (pres : ∀ x, f x ∈ T ↔ x ∈ T)
    (σ : Equiv.Perm R) (c : R → ℂˣ) (eq : ∀ a, f (E a) = (c a : ℂ) • E (σ a)) (a : R) :
    f (H a) = H (σ a) := by
  have nz := LatGen.latticeCocycle_ne_zero K a.val (-a.val)
  have t := congrArg f (eV_eV_neg K ev pd a)
  rw [f.map_lie,eq,eq,smul_lie,lie_smul,map_smul f] at t
  have ne : ⁅E (σ a),E (σ (opp a))⁆ ≠ 0 := by
    intro z
    rw [z,smul_zero,smul_zero] at t
    exact (smul_ne_zero nz (show f (H a) ≠ 0 from fun h =>
      coroot_ne K ev pd a (f.injective (h.trans (map_zero f).symm)))) t.symm
  have neg : σ (opp a) = opp (σ a) := by
    by_contra no
    obtain ⟨b,sep⟩ := sep_roots gen _ _ no
    have ab := torus_comm K ev pd (torus_mem K ev pd b)
      ((pres _).mpr (torus_mem K ev pd a))
    have z : ⁅H b,⁅E (σ a),E (σ (opp a))⁆⁆ = 0 := by
      have h := congrArg (fun v : V => ⁅H b,v⁆) t
      simp only [lie_smul,ab,smul_zero] at h
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (c a).ne_zero)).resolve_left
        (c (opp a)).ne_zero
    rw [leibniz_lie,hV_eV,hV_eV,smul_lie,lie_smul,← add_smul] at z
    have e := (smul_eq_zero.mp z).resolve_right ne
    apply sep
    change _ = (K.form b.val (-(σ a).val) : ℂ)
    rw [map_neg,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
  rw [neg,eV_eV_neg] at t
  obtain ⟨d,hd⟩ : ∃ d : ℂ, f (H a) = d • H (σ a) := by
    rw [smul_smul,smul_smul] at t
    have z := ((inv_smul_eq_iff₀ nz).mpr t).symm
    rw [smul_smul] at z
    exact ⟨_,z⟩
  have e := congrArg f (hV_eV K ev pd a a)
  rw [f.map_lie,eq,hd,map_smul f,root_form,lie_smul,smul_lie,hV_eV,root_form,
    smul_comm,eq,smul_comm ((2 : ℤ) : ℂ)] at e
  have d1 : d = 1 := by
    apply smul_left_injective ℂ (smul_ne_zero (c a).ne_zero
      (smul_ne_zero (by norm_num : ((2 : ℤ) : ℂ) ≠ 0) (eV_ne_zero K ev pd (σ a))))
    dsimp only
    rw [one_smul,e]
  rw [hd,d1,one_smul]

theorem root_isometry (gen : RootsGenerate K)
    (f : V1 K ev pd ≃ₗ⁅ℂ⁆ V1 K ev pd) (pres : ∀ x, f x ∈ T ↔ x ∈ T) :
    ∃ (σ : Equiv.Perm R) (c : R → ℂˣ),
      (∀ a, f (E a) = (c a : ℂ) • E (σ a)) ∧
      (∀ a, f (H a) = H (σ a)) ∧
      ∀ a b, K.form (σ a).val (σ b).val = K.form a.val b.val := by
  obtain ⟨σ,c,eq⟩ := permutes_lines K ev pd f pres gen
  have cor := permutes_coroots K ev pd gen f pres σ c eq
  refine ⟨σ,c,eq,cor,fun a b => ?_⟩
  have t := congrArg f (hV_eV K ev pd a b)
  rw [f.map_lie,cor,map_smul f,eq,lie_smul,hV_eV,smul_comm] at t
  exact_mod_cast smul_left_injective ℂ
    (smul_ne_zero (c b).ne_zero (eV_ne_zero K ev pd (σ b))) t

#print axioms root_isometry
end MonsterRoute.Periodic
