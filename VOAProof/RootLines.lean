import LatticeCartan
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

local notation "T" => latticeCartan K ev pd

theorem root_outside (a : R) : E a ∉ T := by
  intro h
  have t := torus_comm K ev pd (torus_mem K ev pd a) h
  rw [hV_eV,root_form] at t
  exact eV_ne_zero K ev pd a ((smul_eq_zero.mp t).resolve_left (by norm_num))

theorem joint_line (gen : RootsGenerate K) (x : V) (out : x ∉ T)
    (eig : ∀ a : R, ∃ z : ℂ, ⁅H a,x⁆ = z • x) :
    ∃ b : R, ∃ c : ℂˣ, x = (c : ℂ) • E b := by
  classical
  obtain ⟨c,u,hu,rfl⟩ := split_current K ev pd gen x
  choose z hz using eig
  have eq (a b : R) (hb : c b ≠ 0) : (K.form a.val b.val : ℂ) = z a := by
    have t := congrArg (rootPart K ev pd b) (hz a)
    rw [act_split K ev pd a c hu,root_part_sum,map_smul,map_add,root_part_sum,
      root_part_torus K ev pd b hu,add_zero,smul_smul] at t
    exact mul_left_cancel₀ hb ((smul_left_injective ℂ one_ne_zero t).trans (mul_comm _ _))
  obtain ⟨b,hb⟩ : ∃ b, c b ≠ 0 := by
    by_contra! h
    exact out (by simpa only [h,zero_smul,Finset.sum_const_zero,zero_add] using hu)
  have one : (∑ a, c a • E a) = c b • E b := by
    rw [Finset.sum_eq_single b]
    · intro a _ ne
      have h : c a = 0 := by
        by_contra nz
        obtain ⟨d,sep⟩ := sep_roots gen a b ne
        exact sep ((eq d a nz).trans (eq d b hb).symm)
      rw [h,zero_smul]
    · simp
  have t := hz b
  rw [one,← eq b b hb,lie_add,torus_comm K ev pd (torus_mem K ev pd b) hu,add_zero,
    lie_smul,hV_eV,smul_comm,smul_add,root_form] at t
  have u0 := (smul_eq_zero.mp (add_left_cancel (t.symm.trans (add_zero _).symm))).resolve_left
    (by norm_num : ((2 : ℤ) : ℂ) ≠ 0)
  exact ⟨b,Units.mk0 (c b) hb,by rw [one,u0,add_zero]; rfl⟩

theorem sends_line (f : V1 K ev pd ≃ₗ⁅ℂ⁆ V1 K ev pd)
    (pres : ∀ x, f x ∈ T ↔ x ∈ T) (gen : RootsGenerate K) (a : R) :
    ∃ b : R, ∃ c : ℂˣ, f (E a) = (c : ℂ) • E b := by
  apply joint_line K ev pd gen _ (fun h => root_outside K ev pd a ((pres _).mp h))
  intro d
  have h := (pres (f.symm (H d))).mp (by rw [f.apply_symm_apply]; exact torus_mem K ev pd d)
  obtain ⟨c,t⟩ := torus_eigen K ev pd a h
  exact ⟨c,by simpa only [f.map_lie,f.apply_symm_apply,map_smul] using congrArg f t⟩

theorem line_unique (gen : RootsGenerate K) (a b : R) (c d : ℂˣ)
    (h : (c : ℂ) • E a = (d : ℂ) • E b) : a = b := by
  by_contra ne
  obtain ⟨i,sep⟩ := sep_roots gen a b ne
  have t := congrArg (fun v : V => ⁅H i,v⁆) h
  simp only [lie_smul,hV_eV] at t
  rw [smul_comm,smul_comm (d : ℂ),h] at t
  exact sep (smul_left_injective ℂ (smul_ne_zero d.ne_zero (eV_ne_zero K ev pd b)) t)

theorem permutes_lines (f : V1 K ev pd ≃ₗ⁅ℂ⁆ V1 K ev pd)
    (pres : ∀ x, f x ∈ T ↔ x ∈ T) (gen : RootsGenerate K) :
    ∃ (σ : Equiv.Perm R) (c : R → ℂˣ), ∀ a, f (E a) = (c a : ℂ) • E (σ a) := by
  choose σ c eq using sends_line K ev pd f pres gen
  have inj : Function.Injective σ := by
    intro a b h
    apply line_unique K ev pd gen a b (c b) (c a)
    apply f.injective
    change f ((c b : ℂ) • E a) = f ((c a : ℂ) • E b)
    rw [map_smul f,map_smul f,eq,eq,h,smul_comm]
  exact ⟨Equiv.ofBijective σ ((Finite.injective_iff_bijective).mp inj),c,eq⟩

#print axioms permutes_lines
end MonsterRoute.Periodic
