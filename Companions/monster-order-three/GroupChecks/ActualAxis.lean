import ActualCompact
import AxisGeneration
import IsingSign

/-! # The Ising hypotheses on the actual rational axis orbit -/

namespace MonsterRoute.AxisClass
noncomputable section
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.SimpleNat
open VOA.Moonshine.VnatAxioms MonsterRoute.Ising
open scoped ComplexConjugate
local instance weightAddActual : AddCommGroup W := @Submodule.addCommGroup ℂ Vnat Complex.instRing _ _ (VnatVOA.grading 2)
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false

variable (P : Spin.Compact) (g : R)

theorem compact_grade {i j : ℤ} {x y : Vnat}
    (hx : x ∈ VnatVOA.grading i) (hy : y ∈ VnatVOA.grading j) (ne : i ≠ j) :
    natForm (P.bar x) y = 0 := by
  have hw : P.bar omegaNat = omegaNat := Prod.ext P.conformal (map_zero _)
  have h := Spin.two_adj omegaNat_mem 1 (P.bar x) y
  rw [← P.two_mode omegaNat_mem hw, show (2:ℤ)-1=1 by rfl] at h
  change natForm (P.bar (VnatVOA.L 0 x)) y = natForm (P.bar x) (VnatVOA.L 0 y) at h
  rw [VnatVOA.L_zero_grading x hx, VnatVOA.L_zero_grading y hy, map_smulₛₗ,
    map_intCast, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul] at h
  by_contra hn
  exact ne (Int.cast_injective (mul_right_cancel₀ hn h))

def geometry : Geometry VnatVOA (axis g : Vnat) := by
  let B : Vnat →ₗ⋆[ℂ] Vnat →ₗ[ℂ] ℂ := LinearMap.comp natForm P.bar
  refine ⟨B,?_,?_,?_⟩
  · intro x h
    change natForm (P.bar x) x = 0 at h
    by_contra hx
    obtain ⟨z,hz,e⟩ := P.pos x hx
    exact Complex.ofReal_ne_zero.mpr hz.ne' (e.symm.trans h)
  · exact fun hx hy h => compact_grade P hx hy h
  · exact P.axis_adj g

theorem raw_mul :
    Y VnatVOA (axis g : Vnat) 1 (axis g : Vnat) = (2:ℂ) • (axis g : Vnat) := by
  have h := congrArg Subtype.val (axis_normalization g).1
  rw [VertexOperatorAlgebra.griessMul_coe, Submodule.coe_smul] at h
  exact h

theorem mode_two_kill (x y : W) : Y VnatVOA (x:Vnat) 2 (y:Vnat) = 0 := by
  have h := VnatVOA.toPreVertexAlgebra.smul_mem_grading x.property y.property 2
  rw [show (2:ℤ)+2-2-1=1 by rfl,VnatVOA_grading_one] at h
  exact (Submodule.mem_bot ℂ).mp h

theorem mode_high_kill (x y : W) (k : ℤ) (hk : 4 ≤ k) :
    Y VnatVOA (x:Vnat) k (y:Vnat) = 0 := by
  have h := VnatVOA.toPreVertexAlgebra.smul_mem_grading x.property y.property k
  rw [VnatVOA.positivity _ (by omega)] at h
  exact (Submodule.mem_bot ℂ).mp h

theorem mode_three_line (x y : W) :
    ∃ c : ℂ, Y VnatVOA (x:Vnat) 3 (y:Vnat) = c • VnatVOA.vacuum := by
  have h := VnatVOA.toPreVertexAlgebra.smul_mem_grading x.property y.property 3
  rw [show (2:ℤ)+2-3-1=0 by rfl,VnatVOA.vacuum_grade,Submodule.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.symm⟩

theorem isAxis : Ising.Axis VnatVOA (axis g : Vnat) where
  mul := raw_mul g
  two := mode_two_kill _ _
  high := mode_high_kill _ _
  three := by
    obtain ⟨c,hc⟩ := mode_three_line (axis g) (axis g)
    have h := Spin.two_adj (show (axis g : Vnat) ∈ gradingNat 2 from (axis g).property)
      3 (axis g) VnatVOA.vacuum
    change natForm (Y VnatVOA _ 3 _) _ = _ at h
    have hv : natForm VnatVOA.vacuum VnatVOA.vacuum = 1 :=
      natInvForm_normalized vnat_twistedLocality
    rw [hc,LinearMap.map_smul₂,smul_eq_mul,hv,mul_one,show (2:ℤ)-3 = -1 by rfl,
      PreVertexAlgebra.smul_vacuum_neg_one,(axis_normalization g).2] at h
    rw [hc,h]

theorem vac_plus : VnatVOA.vacuum ∈ sector VnatVOA (axis g : Vnat) 0 := by
  have h (j : ℤ) (hj : 0 ≤ j) : A VnatVOA (axis g : Vnat) j VnatVOA.vacuum = 0 :=
    VnatVOA.toPreVertexAlgebra.smul_vacuum_nonneg _ (by omega)
  apply Submodule.subset_span
  apply Word.top 0 1 (VnatVOA.vacuum_mem_grading_zero)
  · exact ⟨by rw [show b 1 = 0 by norm_num [b],zero_smul]; exact h 0 le_rfl,
      fun j hj => h j hj.le⟩
  · decide

private theorem distinct_kill {T : Type*} [AddCommGroup T] [Module ℂ T]
    (v : T) {h : ℂ} (ne : h ≠ 2) (s : 0 = h • v - (2:ℂ) • v) : v = 0 := by
  rw [← sub_smul] at s
  exact (smul_eq_zero.mp s.symm).resolve_left (sub_ne_zero.mpr ne)

theorem eigen_highest (x : W) {h : ℂ} (ne : h ≠ 2)
    (hx : VnatVOA.griessMul (axis g) x = h • x) :
    Highest VnatVOA (axis g : Vnat) (x : Vnat) h := by
  have k := congrArg Subtype.val hx
  rw [VertexOperatorAlgebra.griessMul_coe, Submodule.coe_smul] at k
  have e : H VnatVOA (axis g : Vnat) x = h • (x:Vnat) := k
  refine ⟨e, fun j hj => ?_⟩
  rcases lt_trichotomy j 2 with l | rfl | r
  · rw [show j=1 by omega]
    exact mode_two_kill _ _
  · obtain ⟨c,hc⟩ := mode_three_line (axis g) x
    change A VnatVOA (axis g : Vnat) 2 x = _ at hc
    have s := (isAxis g).shift 2 x
    have hz : H VnatVOA (axis g : Vnat) VnatVOA.vacuum = 0 :=
      VnatVOA.toPreVertexAlgebra.smul_vacuum_nonneg _ (by norm_num)
    rw [hc,e,map_smul,map_smul,hc,hz,smul_zero,Int.cast_ofNat] at s
    exact hc.trans (distinct_kill (c • VnatVOA.vacuum) ne s)
  · exact mode_high_kill _ _ _ (by omega)

include P in
theorem eigen_moves (x : W) {h : ℂ} {d : ℤ} (k : Kind h d)
    (hx : VnatVOA.griessMul (axis g) x = h • x) :
    Moves VnatVOA (axis g : Vnat) (d : ZMod 2) (x:Vnat) := by
  have ne : h ≠ 2 := by cases k <;> norm_num
  intro q n v hv
  exact transfer (geometry P g) (isAxis g) (axis g).property k x.property
    (eigen_highest g x ne hx) hv n

#print axioms geometry
#print axioms isAxis
#print axioms eigen_moves
end
end MonsterRoute.AxisClass
