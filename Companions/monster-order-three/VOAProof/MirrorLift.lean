import MirrorOscillator
import MirrorModule
import MirrorFusion

/-! The two opposite highest spaces in a single ordinary module
are exchanged by one and the same conformal base automorphism. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A C M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra A} {U : VertexOperatorAlgebra C}
    {h : W.grading 1}

structure Copy (D : Core h 0 U) (X : OrdVModule W M) (c : ℂ) (Y : LWModule U) where
  put : Y.carrier →ₗ[ℂ] M
  inj : Function.Injective put
  exact_range : ∀ x, TopAt (fun k => op X k h.val) c x ↔ x ∈ LinearMap.range put
  act : ∀ u k v, put (mode (Y.isMod.YM u) k v) = op X k (D.put u) (put v)

theorem on_top {X : OrdVModule W M} {w : Aut W} (wh : w h.val = -h.val)
    {F : M ≃ₗ[ℂ] M} (cov : ∀ u i x, F (op X i u x) = op X i (w u) (F x))
    (c : ℂ) (x : M) :
    TopAt (fun i => op X i h.val) (-c) (F x) ↔ TopAt (fun i => op X i h.val) c x := by
  unfold TopAt
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  have equ (x y) : F x = F y ↔ x = y := F.injective.eq_iff
  rw [← equ (op X i h.val x),cov,wh,map_neg,
    LinearMap.neg_apply,map_smul,show (if i = 0 then -c else 0) = -(if i = 0 then c else 0)
      by split <;> simp,neg_smul,neg_eq_iff_eq_neg]

theorem carries_peak {D : Core h 0 U} {X : OrdVModule W M} {Y Z : LWModule U}
    {w : Aut W} (wh : w h.val = -h.val) (α : Inclusion U U)
    (base : ∀ u, D.put (α.f u) = w (D.put u))
    {F : M ≃ₗ[ℂ] M} (cov : ∀ u i x, F (op X i u x) = op X i (w u) (F x))
    {c d : ℂ} (eq : d = -c) (p : Copy D X c Y) (q : Copy D X d Z) : Carries α Y Z := by
  subst d
  obtain ⟨g,left⟩ := q.put.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr q.inj)
  let f := g.comp (F.toLinearMap.comp p.put)
  have same (y) : q.put (f y) = F (p.put y) := by
    obtain ⟨z,hz⟩ := (q.exact_range _).mp ((on_top wh cov c _).mpr
      ((p.exact_range _).mpr ⟨y,rfl⟩))
    change q.put (g (F (p.put y))) = _
    rw [← hz,show g (q.put z) = z from LinearMap.congr_fun left z]
  have inj : Function.Injective f := fun a b e => p.inj (F.injective
    (by rw [← same,← same,e]))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := F.surjective (q.put z)
    obtain ⟨y,hy⟩ := (p.exact_range _).mp ((on_top wh cov c x).mp
      ((q.exact_range _).mpr ⟨z,hx.symm⟩))
    exact ⟨y,q.inj (by rw [same,hy,hx])⟩
  refine ⟨LinearEquiv.ofBijective f ⟨inj,surj⟩,fun u k v => q.inj ?_⟩
  change q.put (f (mode (Y.isMod.YM u) k v)) = q.put (mode (Z.isMod.YM (α.f u)) k (f v))
  rw [same,p.act,cov,q.act,same,base]

theorem swap_generators {D : Core h 0 U} {X : OrdVModule W M} {Y Z : LWModule U}
    (roots : ∃ r : Roots W, r.h = h.val ∧ r.k = (0 : W.grading 1).val)
    (p : Copy D X 1 Y) (q : Copy D X (-1) Z) :
    ∃ α : Inclusion U U, Function.Surjective α.f ∧ Carries α Y Z ∧ Carries α Z Y := by
  obtain ⟨r,N,rh,_,put⟩ := D.with_roots roots
  obtain ⟨F,hF⟩ := lift_flip X r h rh
  have wh : r.flip h.val = -h.val := by rw [← rh,r.flip_h]
  have base (u) : D.put (N.symmetry.f u) = r.flip (D.put u) := by
    rw [← put]
    exact N.intertwine u
  exact ⟨N.symmetry,N.onto,carries_peak wh _ base hF rfl p q,
    carries_peak wh _ base hF (by simp) q p⟩

#print axioms swap_generators
end MonsterRoute.Reflection.Single
end
