import MixedRoute
import StrictEnergy

/-! For an odd quiet Leech move the product with inversion cannot have
a quiet successor. If its half-period fixed algebra is quiet, the successor
is Leech and the half-period is inversion on all currents. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {Y Z : Obj} {g h : Aut leechVOA} {n : ℕ}
  {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

theorem mixed_not_quiet (cy : Cyclic n e) (q : Y.quiet) (odd : Odd n)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (cj : Cyclic (2*n) j) :
    ¬ Z.quiet := by
  intro quiet
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy q
  have pn := lt_trans zero_lt_one cy.1
  have gt := above_one cy q F r ph b
  obtain ⟨M,ad,mo,T,⟨ir,k,pk,live,all⟩,_⟩ := first_present (Y := Z) cj
  have low : Bottom T ((k:ℂ)/(2*n:ℕ)) := by
    intro v hv
    obtain ⟨m,rfl⟩ := all v hv
    rw [Complex.add_re,show (m:ℂ)/(2*n:ℕ) = ((m:ℝ)/(2*n:ℕ) : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let s : Sample (g*h) (2*n) := {
    carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz }
  have eq : (k:ℂ)/(2*n:ℕ) = (3-(a:ℂ)/n)/2 :=
    mixed_weight pn odd (by rw [← cj.2.1,pow_orderOf_eq_one]) neg F r ph b s
  have big := strict_energy cj quiet T low live
  have pn' : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  push_cast at eq
  field_simp at eq
  have eq' : (k:ℂ) + a = 3*n := by linear_combination eq
  have : k + a = 3*n := by exact_mod_cast eq'
  omega

theorem leech_of_negation (hz : Good Z) (charge : Z.V.centralCharge = 24) (loud : ¬ Z.quiet)
    (v : Aut Z.V) (neg : ∀ x ∈ Z.V.grading 1, v x = -x) : Iso Z (pack leechVOA) := by
  have ab : Z.comm := by
    let t := currentAction v
    have eq (x : Z.V.grading 1) : t x = -x := Subtype.ext (neg _ x.property)
    intro x y
    have h := t.map_lie x y
    rw [eq,eq,eq,neg_lie,lie_neg,neg_neg] at h
    have t : (2:ℂ) • ⁅x,y⁆ = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h.symm
    exact (smul_eq_zero.mp t).resolve_left (by norm_num)
  obtain ⟨p,_,nd,law⟩ := killing_identity Z.V hz.2.1 hz.2.2 charge
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot loud
  let u : Z.V.grading 1 := ⟨x,hx⟩
  obtain ⟨y,ny⟩ := nd u (fun e => nx (congrArg Subtype.val e))
  have zero : LieAlgebra.ad ℂ (Z.V.grading 1) u = 0 := LinearMap.ext (fun w => ab u w)
  have eq := law u y
  rw [killingForm_apply_apply,zero,LinearMap.zero_comp,map_zero] at eq
  have t := (mul_eq_zero.mp eq.symm).resolve_right ny
  have f := sub_eq_zero.mp ((div_eq_zero_iff.mp t).resolve_right (by norm_num))
  exact (leech_recognition hz).mpr (recognize_leech Z hz charge ab (by exact_mod_cast f))

theorem mixed_is_leech (hz : Good Z) (cy : Cyclic n e) (q : Y.quiet) (odd : Odd n)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (cj : Cyclic (2*n) j)
    {v : Aut Z.V} (sq : v*v = 1) (i : ExtendsFixed v Y.V) :
    Iso Z (pack leechVOA) ∧ ∀ x ∈ Z.V.grading 1, v x = -x := by
  have inv : ∀ x ∈ Z.V.grading 1, v x = -x := fun _ hx => order_two_negates i q sq hx
  have charge := (j.charge hz.1).trans (((forgetFixed (g*h)).charge leech_good.1).symm.trans leechVOA_centralCharge)
  exact ⟨leech_of_negation hz charge (mixed_not_quiet cy q odd neg cj) v inv,inv⟩

#print axioms mixed_is_leech
end MonsterRoute.Canonical.Quartic
