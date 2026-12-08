import HalfCyclic
import ReverseHalf

/-! One old ordinary phase in any half-twist survives in a simple half-twist.
The neutral intertwining condition forces the image to be integral. -/
noncomputable section
namespace MonsterRoute.Canonical.HalfSeed
open VOA VOA.VertexOperatorAlgebra Products Fractional Fractional.Column
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X Z : Obj} {t : Aut X.V} {v : Aut Z.V} {j : ExtendsFixed t Z.V}
    {M : Type} [AddCommGroup M] [Module ℂ M] {N : ℕ}

def Acts (j : ExtendsFixed t Z.V) (T : TwistedModule v 2 M) (p : X.A →ₗ[ℂ] M) : Prop :=
  ∀ (u : (orbifold (Subgroup.zpowers t)).carrier) i x,
    p (X.V.smul u.val i x) = T.YM (j.f u) (2*i) (p x)

variable {T : TwistedModule v 2 M} {p : X.A →ₗ[ℂ] M}

theorem on_weight (h : Acts (X := X) (Z := Z) j T p) {x d} (hx : x ∈ X.V.grading d) :
    p x ∈ T.weight (d:ℂ) := by
  rw [weight_iff]
  have m := h (fixedTheory t).conformalVector 1 x
  rw [j.conformal,mul_one] at m
  have e : X.V.smul X.V.conformalVector 1 x = (d:ℂ) • x := X.V.L_zero_grading _ hx
  exact m.symm.trans ((congrArg p e).trans (map_smul p _ _))

theorem into (h : Acts (X := X) (Z := Z) j T p) (x) : p x ∈ integral T := by
  apply DoubleCover.by_grade X.V (fun y => p y ∈ integral T) _
    (fun _ _ a b => by rw [map_add]; exact Submodule.add_mem _ a b) x
  exact fun d y m => (le_iSup (fun i : ℤ => T.weight (i:ℂ)) d) (on_weight h m)

theorem project_phase (pn : 0 < N) (per : t^N = 1) (root : (-1:ℂ)^N = 1)
    (live : ∃ x ∈ part t (-1), p x ≠ 0) :
    ∃ d x, x ∈ X.V.grading d ∧ x ∈ part t (-1) ∧ p x ≠ 0 := by
  by_contra! none
  obtain ⟨x,hx,nx⟩ := live
  apply nx
  rw [← avg_self pn (by norm_num : (-1:ℂ) ≠ 0) hx]
  apply DoubleCover.by_grade X.V (fun y => p (avg t N (-1) y) = 0) _
    (fun _ _ a b => by rw [map_add,map_add,a,b,add_zero]) x
  exact fun d y m => none d _ (avg_grade m _ _ _) (avg_mem per (by norm_num) root y)

theorem extract (simple : X.V.IsSimple) (pn : 0 < N) (per : t^N = 1) (root : (-1:ℂ)^N = 1)
    (pv : v^2 = 1) (grid : Grid T) (act : Acts (X := X) (Z := Z) j T p)
    (live : ∃ x ∈ part t (-1), p x ≠ 0) :
    ∃ (s : Sample v 2) (q : X.A →ₗ[ℂ] s.carrier),
      Acts (X := X) (Z := Z) j s.twist q ∧ ∃ x ∈ part t (-1), q x ≠ 0 := by
  obtain ⟨d,x,hx,m,nx⟩ := project_phase pn per root live
  let C := orbit T (p x)
  have nonzero : x ≠ 0 := fun e => nx (by rw [e,map_zero])
  have all : part t (-1) ≤ C.comap p := by
    rw [← one_mul (-1:ℂ)]
    apply phase_span simple pn per one_ne_zero (by norm_num) (one_pow _) m nonzero
    intro u hu k
    let a : (orbifold (Subgroup.zpowers t)).carrier := ⟨u,fixed_mem _ (fixed.mp hu)⟩
    exact show p (X.V.smul a.val k x) ∈ C by
      rw [act]
      exact closed (p x) _ _ _ (Column.start _)
  let r := avg t N (-1)
  let f := (p.comp r).codRestrict C (fun y => all (avg_mem per (by norm_num) root y))
  obtain ⟨s,q,keep,eq⟩ := retain pv grid (on_weight act hx) nx
  refine ⟨s,q.comp f,?_,x,m,?_⟩
  · intro u i y
    have he : f (X.V.smul u.val i y) = inside (closed (p x)) (j.f u) (2*i) (f y) := by
      apply Subtype.ext
      change p (avg t N (-1) (X.V.smul u.val i y)) = T.YM _ _ (p (avg t N (-1) y))
      rw [avg_act _ _ _ (u.property _ (Subgroup.mem_zpowers _)),act]
    rw [LinearMap.comp_apply,he,eq,LinearMap.comp_apply]
  · have h : f x = ⟨p x,Column.start _⟩ := Subtype.ext (congrArg p (avg_self pn (by norm_num) m))
    rwa [LinearMap.comp_apply,h]

#print axioms extract
end MonsterRoute.Canonical.HalfSeed
