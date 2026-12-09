import SpinAction

namespace MonsterRoute.AxisClass.Spin
noncomputable section

open VOA VOA.IntegralLattice VOA.Moonshine VOA.Moonshine.AutMonster
open VOA.Moonshine.GriessDictionary VOA.Moonshine.MonsterGriess
open VOA.Moonshine.InvForm VOA.Moonshine.SimpleNat VOA.Moonshine.VnatAxioms
open VOA.SkewIntertwiner
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 800000
set_option Elab.async false

/-- The small interface for the independently constructed ordinary conjugation. -/
structure Compact extends LatticeBar where
  ureal : ∀ x y, leechBV (J x) (J y) = conj (leechBV x y)
  upos : ∀ x : VPlus, x ≠ 0 → ∃ z : ℝ, 0 < z ∧ leechBV (J x) x = (z : ℂ)
  ufix : ∀ a : SpaceB, J (untwistedDict fullShortSign a) = untwistedDict fullShortSign a
  wreal : ∀ x y, TPForm (Wbar x) (Wbar y) = conj (TPForm x y)

theorem two_adj {x : Vnat} (hx : x ∈ gradingNat 2) (n : ℤ) (a b : Vnat) :
    natForm (VnatVOA.smul x n a) b = natForm a (VnatVOA.smul x (2-n) b) := by
  have h := natForm_fhl vnat_twistedLocality 2 x hx n a b
  change natForm (VnatVOA.smul x n a) b = (-1 : ℂ) ^ (2 : ℤ) •
      ∑ j ∈ Finset.range ((2 : ℤ).toNat + 1), ((j.factorial : ℂ)⁻¹) •
        natForm a (VnatVOA.smul ((VnatVOA.L 1 ^ j) x) (2 * 2 - n - 2 - (j : ℤ)) b) at h
  rw [h, show (2 : ℤ).toNat + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  have hL := vnat_L_one_of_two hx
  have h1 : (VnatVOA.L 1 ^ 1) x = 0 := by rw [pow_one, hL]
  have h2 : (VnatVOA.L 1 ^ 2) x = 0 := by rw [pow_two, Module.End.mul_apply, hL, map_zero]
  rw [h1, h2, pow_zero, Module.End.one_apply]
  simp only [PreVertexAlgebra.smul_zero_left, map_zero, smul_zero, add_zero, zero_add]
  norm_num
  rw [show 4 - n - 2 = 2 - n by omega]

namespace Compact
variable (P : Compact)

def bar : Vnat →ₗ⋆[ℂ] Vnat where
  toFun x := (P.J x.1, Wbar x.2)
  map_add' _ _ := Prod.ext (map_add P.J _ _) (map_add Wbar _ _)
  map_smul' _ _ := Prod.ext (map_smulₛₗ P.J _ _) (map_smulₛₗ Wbar _ _)

theorem bar_apply (x : Vnat) : P.bar x = (P.J x.1, Wbar x.2) := rfl

theorem twice_bar (x : Vnat) : P.bar (P.bar x) = x :=
  by rw [bar_apply,bar_apply]; exact Prod.ext (P.twice x.1) (Wbar_twice x.2)

theorem bar_form (x y : Vnat) : natForm (P.bar x) (P.bar y) = conj (natForm x y) := by
  rw [natForm_apply, natForm_apply, map_add]
  exact congrArg₂ (· + ·) (P.ureal _ _) (P.wreal _ _)

theorem pos (x : Vnat) (hx : x ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ natForm (P.bar x) x = (z : ℂ) := by
  rcases x with ⟨u,t⟩
  rw [natForm_apply,bar_apply]
  change ∃ z : ℝ, 0 < z ∧ leechBV (P.J u) u + TPForm (Wbar t) t = (z : ℂ)
  by_cases hu : u = 0
  · subst u
    have ht : t ≠ 0 := fun h => hx (Prod.ext rfl h)
    simpa using positive t ht
  obtain ⟨a, ha, ea⟩ := P.upos u hu
  rw [ea]
  by_cases ht : t = 0
  · subst t
    exact ⟨a, ha, by simp⟩
  obtain ⟨b, hb, eb⟩ := positive t ht
  exact ⟨a+b, add_pos ha hb, by rw [eb, Complex.ofReal_add]⟩

theorem bar_axis (g : R) : P.bar (axis g : Vnat) = (axis g : Vnat) := by
  rw [axis, Submodule.coe_smul, map_smulₛₗ, griessNat_coe, bar_apply]
  simp only [P.ufix, Wbar_dictionary, map_div₀, map_one, map_ofNat]

theorem snd_mode (x y : Vnat) (n : ℤ) :
    (P.bar (VnatVOA.smul x n y)).2 = (VnatVOA.smul (P.bar x) n (P.bar y)).2 := by
  change Wbar (mode (YN x) n y).2 = (mode (YN (P.bar x)) n (P.bar y)).2
  rw [mode_YN, mode_YN, bar_apply, bar_apply]
  simp only [map_add, leechWsk, mode_Wsk, wModeLin_apply]
  exact congrArg₂ (· + ·) (P.toLatticeBar.skew _ _ _) (P.toLatticeBar.mixed x.1 n y.2)

theorem ordinary_mode (x y : Vnat) (n : ℤ) (hy : y.2 = 0) :
    P.bar (VnatVOA.smul x n y) = VnatVOA.smul (P.bar x) n (P.bar y) := by
  refine Prod.ext ?_ (P.snd_mode x y n)
  change P.J (mode (YN x) n y).1 = (mode (YN (P.bar x)) n (P.bar y)).1
  rw [mode_YN, mode_YN, bar_apply, bar_apply]
  simp only [hy, map_zero, add_zero]
  exact P.toLatticeBar.ordinary _ _ _

/-- The possible error lies in the ordinary row. Test it against itself
after conjugation, using only covariance on ordinary second inputs. -/
theorem two_mode {x : Vnat} (hx : x ∈ gradingNat 2) (hr : P.bar x = x) (n : ℤ) (y : Vnat) :
    P.bar (VnatVOA.smul x n y) = VnatVOA.smul x n (P.bar y) := by
  let d := P.bar (VnatVOA.smul x n y) - VnatVOA.smul x n (P.bar y)
  have hd : d.2 = 0 := by
    change (P.bar (VnatVOA.smul x n y)).2 - (VnatVOA.smul x n (P.bar y)).2 = 0
    rw [P.snd_mode, hr]
    exact sub_self (VnatVOA.smul x n (P.bar y)).2
  have ho := P.ordinary_mode x d (2-n) hd
  rw [hr] at ho
  have flip (u v : Vnat) :
      natForm u (VnatVOA.smul x n v) = natForm (VnatVOA.smul x (2-n) u) v := by
    rw [two_adj hx, show 2-(2-n) = n by omega]
  have hz : natForm (P.bar d) d = 0 := by
    change natForm (P.bar d)
      (P.bar (VnatVOA.smul x n y) - VnatVOA.smul x n (P.bar y)) = 0
    rw [map_sub (natForm (P.bar d)), P.bar_form, flip, flip, ← ho, P.bar_form, sub_self]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨z, hp, he⟩ := P.pos d hn
  exact (Complex.ofReal_ne_zero.mpr hp.ne') (he.symm.trans hz)

theorem axis_adj (g : R) (j : ℤ) (u v : Vnat) :
    natForm (P.bar (VnatVOA.smul (axis g : Vnat) (j+1) u)) v =
      natForm (P.bar u) (VnatVOA.smul (axis g : Vnat) (-j+1) v) := by
  have hx : (axis g : Vnat) ∈ gradingNat 2 := (axis g).property
  rw [P.two_mode hx (P.bar_axis g), two_adj hx, show 2-(j+1) = -j+1 by omega]

end Compact

#print axioms Compact.pos
#print axioms Compact.two_mode
#print axioms Compact.axis_adj

end
end MonsterRoute.AxisClass.Spin
