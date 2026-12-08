import MoonPairing

/-! Average a weight-two operator killing the conformal vector.
With the normalization used for the shell identities, its eigenvalue
on the orthogonal complement is exactly the original trace. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster MonsterAction MonsterGriess GriessDictionary
open Canonical Canonical.ZhuTest Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
local notation "V" => VnatVOA
local notation "B" => MoonTwo
local notation "w" => VnatVOA.conformalVector
local notation "Q" => SimpleNat.natForm

local notation "o" => vnatConformalTwo
local notation "tr" => LinearMap.trace ℂ MoonTwo
local notation "G" => Aut VnatVOA
abbrev turn (g : Aut VnatVOA) := GriessAut.autRestrict g 2
variable [Fintype (Aut VnatVOA)]
local notation "c" => ((196883:ℂ) / Fintype.card (Aut VnatVOA))

def averaged (D : End ℂ MoonTwo) : End ℂ MoonTwo :=
  c • ∑ g : G, (turn g).symm.conj D

theorem averaged_trace (D : End ℂ MoonTwo) : tr (averaged D) = 196883 * tr D := by
  let _ := (V).finrank 2
  simp only [averaged,map_smul,map_sum,LinearMap.trace_conj',Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul]
  have nz : (Fintype.card (Aut VnatVOA) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem averaged_form (D : End ℂ MoonTwo) (x y : MoonTwo) :
    form (averaged D x) y = c * ∑ g : G, form (D (turn g x)) (turn g y) := by
  simp only [averaged,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have h (a b) : form (turn g a) (turn g b) = form a b := natForm_autRestrict g a b
  rw [← h _ y]
  change form (turn g ((turn g).symm (D (turn g x)))) _ = _
  rw [LinearEquiv.apply_symm_apply]

theorem unchanged (D : End ℂ MoonTwo) (h : Aut VnatVOA) (x y : MoonTwo) :
    form (averaged D (turn h x)) (turn h y) = form (averaged D x) y := by
  rw [averaged_form,averaged_form]
  have mul (g : G) (u : MoonTwo) : turn g (turn h u) = turn (g*h) u := Subtype.ext rfl
  simp_rw [mul]
  exact congrArg (c * ·) (Equiv.sum_comp (Equiv.mulRight h)
    (fun g => form (D (turn g x)) (turn g y)))

theorem two_scalars (D : End ℂ MoonTwo) :
    ∃ a b : ℂ, ∀ x y, form (averaged D x) y =
      a * form x y + b * (form x o * form y o) := by
  let f : MoonTwo →ₗ[ℂ] MoonTwo →ₗ[ℂ] Vnat :=
    { toFun := fun x => (form (averaged D x)).smulRight w
      map_add' := by intros; apply LinearMap.ext; simp [add_smul]
      map_smul' := by intros; apply LinearMap.ext; simp [smul_smul] }
  obtain ⟨u,v,t⟩ := invariant_pair f (by
    intro g hg x y
    let h := gmatLift ⟨g,hg⟩
    have e (z) : turn h (griessNat z) = griessNat (g z) :=
      Subtype.ext (gmatLift_apply_griessNat ⟨g,hg⟩ z)
    rw [← e,← e]
    exact congrArg (· • w) (unchanged D h _ _))
  let l := Q w
  have norm : l w = 12 := unit_norm
  refine ⟨l u / 12,l v / 12,fun x y => ?_⟩
  have h := congrArg l (t x y)
  change l (form (averaged D x) y • w) = l (form x y • u + (form x o * form y o) • v) at h
  rw [map_smul,map_add,map_smul,map_smul,norm,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  linear_combination h/12

theorem scalar_trace (D : End ℂ MoonTwo) (kill : D o = 0)
    (x : MoonTwo) (orth : form x o = 0) :
    form (averaged D x) x = tr D * form x x := by
  let _ := (V).finrank 2
  have fix (g : G) : turn g o = o := Subtype.ext g.map_omega
  have z : averaged D o = 0 := by
    have t (g : G) : (turn g).symm.conj D o = 0 := by
      change (turn g).symm (D (turn g o)) = 0
      rw [fix,kill]
      exact (turn g).symm.map_zero
    simp only [averaged,LinearMap.smul_apply,LinearMap.sum_apply,t,Finset.sum_const_zero,smul_zero]
  obtain ⟨a,b,h⟩ := two_scalars D
  have e : averaged D = a • LinearMap.id + b • (form o).smulRight o := by
    apply LinearMap.ext
    intro u
    apply pair_ext
    intro v
    rw [h,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,map_add,map_smul,map_smul,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,pair_symm o u,pair_symm o v]
    simp only [smul_eq_mul]
  have p := h o o
  rw [z,map_zero,LinearMap.zero_apply,unit_norm] at p
  have q := averaged_trace D
  rw [e,map_add,map_smul,map_smul,LinearMap.trace_smulRight,unit_norm,LinearMap.trace_id,
    two_dim,smul_eq_mul,smul_eq_mul] at q
  push_cast at q
  have eq : a = tr D := by linear_combination q/196883 + p/(12*196883)
  rw [h,orth,zero_mul,mul_zero,add_zero,eq]

#print axioms scalar_trace
end MonsterRoute.Involutions
