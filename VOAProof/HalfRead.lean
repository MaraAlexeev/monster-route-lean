import HalfRetain
import HalfSeed
import PlusTest

/-! Preserve one odd ordinary module inside a simple subquotient.
The twisting automorphism may be trivial. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Products Fractional Fractional.Column
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {g : Aut X.V} {z : Aut Y.V}
    {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {D : VertexOperatorAlgebra A}

structure HalfRead (I : FixedCopy D z) (j : Inclusion D X.V) (T : TwistedModule g 2 M) where
  f : Y.A →ₗ[ℂ] M
  act : ∀ u i x, f (Y.V.smul (I.j.f u) i x) = T.YM (j.f u) (2*i) (f x)
  live : ∃ x ∈ part z (-1), f x ≠ 0

namespace HalfRead
variable {I : FixedCopy D z} {j : Inclusion D X.V} {T : TwistedModule g 2 M} (P : HalfRead I j T)

theorem weight {x d} (h : x ∈ Y.V.grading d) : P.f x ∈ T.weight (d:ℂ) := by
  rw [weight_iff]
  have m := P.act D.conformalVector 1 x
  rw [I.j.conformal,j.conformal,mul_one] at m
  have e : Y.V.smul Y.V.conformalVector 1 x = (d:ℂ) • x := Y.V.L_zero_grading _ h
  exact m.symm.trans ((congrArg P.f e).trans (map_smul P.f _ _))

theorem into (x) : P.f x ∈ integral T := by
  apply DoubleCover.by_grade Y.V (fun y => P.f y ∈ integral T) _
    (fun _ _ a b => by rw [map_add];exact Submodule.add_mem _ a b) x
  exact fun d y m => (le_iSup (fun i : ℤ => T.weight (i:ℂ)) d) (P.weight m)

include P in
theorem extract (sy : Y.V.IsSimple) (per : z^2 = 1) (pg : g^2 = 1) :
    ∃ s : Sample g 2, Nonempty (HalfRead I j s.twist) := by
  obtain ⟨d,x,hx,m,nx⟩ := HalfSeed.project_phase (by decide : 0 < 2) per (by norm_num) P.live
  let C := orbit T (P.f x)
  have all : part z (-1) ≤ C.comap P.f := by
    rw [← one_mul (-1:ℂ)]
    apply phase_span sy (by decide) per one_ne_zero (by norm_num) (one_pow _) m
      (show x ≠ 0 from fun e => nx (by rw [e,map_zero]))
    intro u hu k
    obtain ⟨a,rfl⟩ := (I.range _).mp (fixed.mp hu)
    exact show P.f (Y.V.smul (I.j.f a) k x) ∈ C by
      rw [P.act]
      exact closed (P.f x) _ _ _ (Column.start _)
  let r := avg z 2 (-1)
  let f := (P.f.comp r).codRestrict C (fun y => all (avg_mem per (by norm_num) (by norm_num) y))
  obtain ⟨s,q,keep,eq⟩ := retain_free pg (P.weight hx) nx
  refine ⟨s,⟨⟨q.comp f,?_,x,m,?_⟩⟩⟩
  · intro u i y
    have he : f (Y.V.smul (I.j.f u) i y) = inside (closed (P.f x)) (j.f u) (2*i) (f y) := by
      apply Subtype.ext
      change P.f (avg z 2 (-1) (Y.V.smul (I.j.f u) i y)) = T.YM _ _ (P.f (avg z 2 (-1) y))
      rw [avg_act _ _ _ (I.fx u),P.act]
    rw [LinearMap.comp_apply,he,eq,LinearMap.comp_apply]
  · have h : f x = ⟨P.f x,Column.start _⟩ := Subtype.ext (congrArg P.f (avg_self (by decide) (by norm_num) m))
    rwa [LinearMap.comp_apply,h]

end HalfRead

theorem identify_partial {w : Aut X.V} {I : FixedCopy D z} {J : FixedCopy D w}
    (hy : Good Y) (hx : Good X) (per : z^2 = 1) (pw : w^2 = 1)
    (P : I.PartialMap J (-1)) : point Y = point X := by
  let c : Cycle z w 2 := ⟨by decide,per,pw,hy.2.1.simple,hx.2.1.simple⟩
  obtain ⟨_,_,S⟩ := P.strip I J hy.2.1 hx.2.1 c (by norm_num) (by norm_num)
  have u : Anchor z w (I.pairs J) :=
    I.graph_pairs J per c.pos ▸ (I.neutral J per c.pos).anchor
  obtain ⟨k,b,_⟩ := S.identify u c (IsPrimitiveRoot.neg_one 0 (by decide))
  exact same.mpr ⟨k,b⟩

#print axioms HalfRead.extract
#print axioms identify_partial
end MonsterRoute.Canonical
