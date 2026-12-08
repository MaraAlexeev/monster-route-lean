import PoleWeight
import ReturnCriterion
import CuspGeometry

/-! Separate a statement about ordinary McKay–Thompson functions
from the existence of products on the two-circle summands. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Reflection Involutions Quartic Gluing Heat Heat.Twining
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def insertMoon (g : Aut VnatVOA) (p : 0 < orderOf g) : disk 1 :=
  characterDisk moon_good.2.1 g (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,p,pow_orderOf_eq_one g⟩)

/-- A regular nonzero value or a pole whose exponential and step agree. -/
def cusp_alternatives (a : disk 1) : Prop :=
  ∃ (f : disk 1) (r : ℝ), expansion a f 0 r ∨ expansion a f r r

theorem realized_grid {g : Aut VnatVOA} (p : 0 < orderOf g) (move : has_move g)
    (s : Sample g (orderOf g)) : ∃ m : ℕ, 0 < m ∧ s.w = (m:ℂ)/orderOf g := by
  obtain ⟨Y,_,e,cy⟩ := move
  obtain ⟨M,ad,mo,T,⟨ir,a,ha,live,all⟩,_⟩ := first_present (Y := Y) cy
  have low : Bottom T ((a:ℂ)/orderOf g) := by
    intro v hv
    obtain ⟨k,rfl⟩ := all v hv
    rw [Complex.add_re,show (k:ℂ)/orderOf g = ((k:ℝ)/orderOf g : ℝ) by push_cast; rfl,
      Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let t : Sample g (orderOf g) :=
    {carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz}
  exact ⟨a,ha,correct t (pow_orderOf_eq_one g)
    (complete s p (pow_orderOf_eq_one g) moon_good.2.1 moon_good.2.2)⟩

theorem quiet_weight {g : Aut VnatVOA} (p : 0 < orderOf g) (move : has_move g)
    (no : ¬ reads_current g (orderOf g)) (law : cusp_alternatives (insertMoon g p))
    (s : Sample g (orderOf g)) : s.w = 1-1/(orderOf g:ℂ) := by
  have per := pow_orderOf_eq_one g
  obtain ⟨f,r,h|h⟩ := law
  · have eq : s.w = 1 := by
      simpa using expansion_weight s p per moon_good.2.1 moon_good.2.2 moon_charge h
    exfalso
    apply no
    refine ⟨s.w,complete s p per moon_good.2.1 moon_good.2.2,0,?_⟩
    have t := (positive_reading s p per moon_good.2.1 moon_good.2.2 0).mpr
      (by rw [occupied_iff,PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact vacuum_unit s)
    obtain ⟨a,h₁,h₂⟩ := t
    exact ⟨a,by simp [eq],h₁,h₂⟩
  · obtain ⟨m,hm,e⟩ := realized_grid p move s
    exact pole_weight s p per rfl moon_good.2.1 moon_good.2.2 moon_charge hm e h

def products_available {g : Aut VnatVOA} (s : Sample g (orderOf g)) : Prop :=
  ∃ (_fin : Fintype (glue (orderOf g))) (A : Type) (_add : AddCommGroup A)
    (_mod : @Module ℂ A _ _add.toAddCommMonoid)
    (D : Fields (glue (orderOf g)) A) (C : Conformal D), TraceLaw D.P ∧ Nonempty (Summands C s)

theorem full_of_cusps {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications)
    (cusps : ∀ g : Aut VnatVOA, ∀ p : 2 ≤ orderOf g, ¬ IsConj g moonSign → has_move g →
      ¬ reads_current g (orderOf g) → cusp_alternatives (insertMoon g (by omega)))
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      ¬ reads_current g (orderOf g) → ∃ s : Sample g (orderOf g), products_available s) : Goal G := by
  apply full_of_reflections iso l
  intro g p off move no
  obtain ⟨s,t⟩ := fields g p off move no
  exact ⟨s,quiet_weight (by omega) move no (cusps g p off move no) s,t⟩

#print axioms quiet_weight
#print axioms full_of_cusps
#check full_of_cusps
end MonsterRoute.Canonical
end

/-! For a realized quiet turn, it suffices to exclude a zero limit
of the ordinary McKay–Thompson function at the cusp zero. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat Heat.Twining VOA.Moonshine.ConwayNorton
open Filter Topology PowerSeries UpperHalfPlane
open scoped UpperHalfPlane Real
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem inserted_series (g : Aut VnatVOA) (p : 0 < orderOf g) :
    (insertMoon g p).val = 1 + X * mckayThompson g :=
  moon_trace moon_good.2.1 g

theorem inserted_function (g : Aut VnatVOA) (p : 0 < orderOf g) :
    laurent (insertMoon g p) = mckayThompsonFun g := by
  funext τ
  have h := circle_sum (insertMoon g p) (z := qPar τ)
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos) τ.im_pos)
    (by rw [qPar,Function.Periodic.norm_qParam,div_one]; ring_nf; rfl)
  have ne : qPar τ ≠ 0 := Function.Periodic.qParam_ne_zero _
  change (∑' n, coeff n (insertMoon g p).val * qPar τ ^ n) / qPar τ = _
  rw [h.tsum_eq_zero_add,add_div,← tsum_div_const,mckayThompsonFun]
  congr 1
  · simp [inserted_series]
  apply tsum_congr
  intro n
  rw [inserted_series,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ ne]
  simp

def nonvanishing_cusp (g : Aut VnatVOA) : Prop :=
  ¬ Tendsto (fun τ : ℍ => mckayThompsonFun g (ModularGroup.S • τ)) atImInfty (𝓝 0)

theorem moon_alternatives (g : Aut VnatVOA) (p : 0 < orderOf g) (no : nonvanishing_cusp g ∨ ∃ τ, mckayThompsonFun g τ = 0) :
    cusp_alternatives (insertMoon g p) := by
  obtain ⟨Γ,M,pos,det,inc,comm,H⟩ := conwayNortonGammaOne_holds g
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,p,pow_orderOf_eq_one g⟩)
  apply alternatives _ _ pos det inc comm
  · rwa [inserted_function]
  · unfold at_zero
    rw [inserted_function]
    exact no
  · simp [inserted_series]

theorem weight_from_cusp {g : Aut VnatVOA} (p : 0 < orderOf g) (move : has_move g)
    (quiet : ¬ reads_current g (orderOf g)) (no : nonvanishing_cusp g)
    (s : Sample g (orderOf g)) : s.w = 1 - 1/(orderOf g:ℂ) :=
  quiet_weight p move quiet (moon_alternatives g p (.inl no)) s

theorem weight_from_interior_zero {g : Aut VnatVOA} (p : 0 < orderOf g) (move : has_move g)
    (quiet : ¬ reads_current g (orderOf g)) (zero : ∃ τ, mckayThompsonFun g τ = 0)
    (s : Sample g (orderOf g)) : s.w = 1 - 1/(orderOf g:ℂ) :=
  quiet_weight p move quiet (moon_alternatives g p (.inr zero)) s

theorem full_of_nonvanishing {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications)
    (cusps : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      ¬ reads_current g (orderOf g) → nonvanishing_cusp g)
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      ¬ reads_current g (orderOf g) → ∃ s : Sample g (orderOf g), products_available s) : Goal G :=
  full_of_cusps iso l (fun g p off move no => moon_alternatives g (by omega)
    (.inl (cusps g p off move no))) fields

#print axioms inserted_function
#print axioms weight_from_cusp
#print axioms weight_from_interior_zero
#print axioms full_of_nonvanishing
#check full_of_nonvanishing
end MonsterRoute.Canonical
end
