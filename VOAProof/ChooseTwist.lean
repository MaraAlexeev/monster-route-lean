import TwistOrbit

/-! Any lowest-weight irreducible sample for this turn may be used
to study the same destination. It need not come from the construction. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical VOA.LatGen VOA.Moonshine
open VOA.IntegralLattice HeisenbergN
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "V" => leechVOA
local notation "L" => leech
local notation "E" => latChargeGen leech
local notation "Λ" => leech.carrier
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "bigr" => bigradα leech
variable {g : Aut leechVOA} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

open DoubleCover

theorem transfer_use {s t : Sample g N} (eq : Same s t) {Y : Obj}
    (p : usesFirst s.twist Y) : usesFirst t.twist Y := by
  obtain ⟨f,h⟩ := eq
  obtain ⟨z,a,⟨D⟩⟩ := p
  refine ⟨z,a,⟨⟨D.hn,D.period,D.primitive,D.base,f.toLinearMap.comp D.p,?_,?_,?_,?_,?_⟩⟩⟩
  · intro u i x
    simp only [LinearMap.comp_apply,D.intertwine,firstModes,LinearEquiv.coe_coe,h]
  · intro x
    rw [LinearMap.comp_apply,D.eigen,map_smul,LinearMap.comp_apply]
  · intro x hx zero
    exact D.inj x hx (f.injective (zero.trans (map_zero f).symm))
  · obtain ⟨x,hx,ne⟩ := D.live
    exact ⟨x,hx,fun e => ne (f.injective (e.trans (map_zero f).symm))⟩
  · rw [LinearMap.range_comp,D.range,transport_integral s.twist t.twist f h]

theorem unrotate_use (s : Sample g N) (χ : Characters g) {Y : Obj}
    (use : usesFirst (rotated s χ).twist Y) : usesFirst s.twist Y := by
  obtain ⟨z,a,⟨D⟩⟩ := use
  let j := restrict (turnMap χ) (turn_comm χ)
  have bij : Function.Bijective j.f := ⟨j.inj,
    restrict_surj _ _ (rotation χ).toLinearEquiv.bijective⟩
  let i := j.inverse bij
  have ran (x) : z x = x ↔ x ∈ LinearMap.range (D.base.j.comp i).f := by
    rw [D.base.range]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := (j.inverse_bijective bij).2 u
      exact ⟨v,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨i.f u,rfl⟩
  refine ⟨z,a,⟨⟨D.hn,D.period,D.primitive,⟨D.base.j.comp i,ran⟩,D.p,?_,
    D.eigen,D.inj,D.live,D.range⟩⟩⟩
  intro u k x
  have h : j.f (i.f u) = u := (LinearEquiv.ofBijective j.f bij).apply_symm_apply u
  have eq := congrArg Subtype.val h
  dsimp only [j] at eq
  rw [restrict_val] at eq
  have t := D.intertwine (i.f u) k x
  change _ = s.twist.YM ((turnMap χ).f (i.f u).val) _ (D.p x) at t
  rw [eq] at t
  exact t

theorem choose_twist {Y : Obj} (q : Y.quiet) {e : ExtendsFixed g Y.V}
    (cy : Cyclic N e) (s : Sample g N) : usesFirst s.twist Y := by
  obtain ⟨B,ad,mo,S,⟨ir,a,_,occ,all⟩,use⟩ := first_present (Y := Y) cy
  have low : Bottom S ((a:ℂ)/N) := by
    intro v hv
    obtain ⟨d,rfl⟩ := all v hv
    rw [Complex.add_re,show (d:ℂ)/N = ((d:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
  let t : Sample g N :=
    {carrier := B, twist := S, simple := ir, w := _, low := low, x := x, mem := hx, ne := ne}
  have free : FreeCurrents g := by
    intro x hx fix
    by_contra nz
    exact fixed_survives e hx nz fix q
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  obtain ⟨χ,ψ,h⟩ := orbit_meets (lt_trans zero_lt_one cy.1) per free (Lifts.free_of_quiet e q) t s
  exact unrotate_use s ψ (transfer_use h (rotate_use t χ use))

#print axioms choose_twist
end MonsterRoute.Fractional
