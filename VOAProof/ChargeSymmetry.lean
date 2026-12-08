import NeutralPlane

/-! From the neutral theory and one charged current, construct a single
ambient reflection. It acts on every highest space at once. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

variable {C : Type} [AddCommGroup C] [Module ℂ C] {R : VertexOperatorAlgebra C}
  {h k : W.grading 1}

structure Axes (h k : W.grading 1) : Prop where
  regular : StronglyRational W
  commute : ⁅h,k⁆ = 0
  cross : W.smul h 1 k = 0
  hh : W.smul h 1 h ≠ 0
  kk : W.smul k 1 k ≠ 0
  charges : Submodule.span ℂ {x | Charged h k x} = ⊤

theorem Core.with_roots (D : Core h k R)
    (roots : ∃ r : Roots W, r.h = h.val ∧ r.k = k.val) :
    ∃ (r : Roots W) (N : Neutral r R), r.h = h.val ∧ r.k = k.val ∧ N.put = D.put := by
  obtain ⟨r,rh,rk⟩ := roots
  have peak (x) : r.Peak 0 0 x ↔ HighestAt h k 0 0 x := by rw [Roots.Peak,rh,rk]; rfl
  obtain ⟨q,inv⟩ := D.put.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.inj)
  have left (u) : q (D.put u) = u := LinearMap.congr_fun inv u
  have right (x) (m : r.Peak 0 0 x) : D.put (q x) = x := by
    obtain ⟨u,rfl⟩ := (D.image _).mp ((peak _).mp m)
    rw [left]
  let N : Neutral r R := ⟨D.put,q,left,right,
    fun u => (peak _).mpr ((D.image _).mpr ⟨u,rfl⟩),D.vacuum,D.product,by rw [rh,rk]; exact D.stress⟩
  exact ⟨r,N,rh,rk,rfl⟩

theorem Core.reflection (D : Core h k R) (quiet : R.grading 1 = ⊥)
    (axes : Axes h k) (e : W.grading 1) (ne : e ≠ 0)
    (he : ⁅h,e⁆ = (2:ℂ) • e) (ke : ⁅k,e⁆ = 0) :
    ∃ (r : Roots W) (N : Neutral r R), r.h = h.val ∧ r.k = k.val ∧ N.put = D.put := by
  obtain ⟨f,hf,kf,pair⟩ := opposite_partner axes.regular h k e axes.charges ne he ke
  let p : Plane W :=
    ⟨h,k,e,f,he,hf,ke,kf,D.plane quiet axes.commute axes.cross axes.hh axes.kk,
      axes.cross,axes.kk,pair⟩
  obtain ⟨r,rh,rk⟩ := p.roots
  change r.h = h.val at rh
  change r.k = k.val at rk
  exact D.with_roots ⟨r,rh,rk⟩

/-- With charges written as differences and sums, reflection interchanges
the two indices. The very same change of fixed coordinates works for all
of them. -/
theorem Core.exchange (D : Core h k R) (quiet : R.grading 1 = ⊥)
    (axes : Axes h k) (e : W.grading 1) (ne : e ≠ 0)
    (he : ⁅h,e⁆ = (2:ℂ) • e) (ke : ⁅k,e⁆ = 0) :
    ∃ (w : Aut W) (α : Inclusion R R), Function.Surjective α.f ∧
      (∀ u, w (D.put u) = D.put (α.f u)) ∧
      ∀ i j m : ℂ, ∀ x,
        HighestAt h k (j-i) (m*(j+i)) (w x) ↔ HighestAt h k (i-j) (m*(i+j)) x := by
  obtain ⟨r,N,rh,rk,eq⟩ := D.reflection quiet axes e ne he ke
  refine ⟨r.flip,N.symmetry,N.onto,fun u => ?_,fun i j m x => ?_⟩
  · rw [← eq]
    exact (N.intertwine u).symm
  have t := r.peak_flip (i-j) (m*(i+j)) x
  rw [neg_sub,Roots.Peak,Roots.Peak,rh,rk] at t
  rw [add_comm j i]
  exact t

#print axioms Core.reflection
#print axioms Core.exchange
end MonsterRoute.Reflection
