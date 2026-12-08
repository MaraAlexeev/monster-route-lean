import StripSeed
import StripTransport

/-! A single nonzero neutral intertwiner gives an invertible graph.
The opposite pair already suffices for a right inverse. This avoids
choosing or normalizing any intertwining operator between moving phases. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {R : VertexOperatorAlgebra C}
  {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}
local notation "Space" => Submodule ℂ (A × B)
local infixl:70 " ⊙ " => join V W

theorem Match.anchor (D : Match g z 1) : Anchor g z (D.graph 1) := by
  refine ⟨D.cover D.base,⟨?_,?_⟩,D.graph_mem.mpr ⟨fixed.mpr g.map_vacuum,D.vac⟩,
    D.graph_mem.mpr ⟨fixed.mpr g.map_omega,D.om⟩,D.graph_left _⟩
  · intro y hy
    exact (D.graph_mem.mp hy).2.symm.trans (map_zero D.f)
  · intro x hx
    obtain ⟨h,e⟩ := D.graph_mem.mp hx
    exact D.base.2.1 h (Submodule.zero_mem _) (e.trans (map_zero D.f).symm)

namespace Transfer
variable {D : Match g z 1} (T : Transfer D a b)

def graph : Space :=
  ((part g a).comap (LinearMap.fst ℂ A B)) ⊓
    LinearMap.ker (T.f.comp (LinearMap.fst ℂ A B) - LinearMap.snd ℂ A B)

theorem graph_mem {p : A × B} : p ∈ T.graph ↔ p.1 ∈ part g a ∧ T.f p.1 = p.2 := by
  simp [graph,sub_eq_zero]

theorem based : Based V W (D.graph 1) T.graph := by
  refine ⟨D.anchor.unit,le_antisymm (bound V W ?_) ?_,le_antisymm (bound V W ?_) ?_⟩
  · intro p hp q hq i
    obtain ⟨s,e⟩ := D.graph_mem.mp hp
    obtain ⟨t,d⟩ := T.graph_mem.mp hq
    have m := multiply s t i
    rw [one_mul] at m
    exact T.graph_mem.mpr ⟨m,by simp only [act,T.acts _ (fixed.mp s),e,d]⟩
  · intro p hp
    simpa [act,PreVertexAlgebra.smul_vacuum_left] using basic V W D.anchor.vac hp (-1)
  · intro p hp q hq i
    obtain ⟨s,e⟩ := T.graph_mem.mp hp
    obtain ⟨t,d⟩ := D.graph_mem.mp hq
    have m := multiply s t i
    rw [mul_one] at m
    exact T.graph_mem.mpr ⟨m,by simp only [act,T.on_right (fixed.mp t),e,d]⟩
  · intro p hp
    simpa [act,V.smul_vacuum_neg_one,W.smul_vacuum_neg_one] using basic V W hp D.anchor.vac (-1)

theorem strip_of_self (vac : V.vacuum ≠ 0) (v : V.SelfDual) (w : StronglyRational W)
    (c : Cycle g z n) (nz : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1) (rb : b^n = 1) :
    Strip g z (D.graph 1) a b T.graph := by
  obtain ⟨F,inv,rad,p⟩ := DoubleCover.normalized_of_self vac v
  obtain ⟨Q,iq,rq,q⟩ := DoubleCover.normalized w
  obtain ⟨y,hy,t,ht,ny,_,eq⟩ := T.dual c nz nb ra rb inv iq rad rq
  let Y := Submodule.span ℂ ({(y,t)} : Set (A × B))
  have yt : (y,t) ∈ Y := Submodule.subset_span (Set.mem_singleton _)
  refine ⟨nz,nb,?_,T.based,Y,?_⟩
  · rintro ⟨x,s⟩ h
    obtain ⟨hx,rfl⟩ := (show x ∈ part g a ∧ T.f x = s from T.graph_mem.mp h)
    exact ⟨hx,T.into _ hx⟩
  have inc : T.graph ⊙ Y ≤ D.graph 1 := by
    apply bound
    intro x hx u hu i
    have m : Y ≤ (D.graph 1).comap (left V W x i) := by
      apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      obtain ⟨r,e⟩ := T.graph_mem.mp hx
      have j := multiply r hy i
      rw [mul_inv_cancel₀ nz] at j
      change act V W x i (y,t) ∈ D.graph 1
      exact D.graph_mem.mpr ⟨j,by simpa only [act,e] using T.opposite c nz nb ra inv iq rq (p.trans q.symm) hy ht eq r i⟩
    exact m hu
  have full := phase_span c.simple c.pos c.per nz (inv_ne_zero nz) ra hy ny
    ((T.graph ⊙ Y).map (LinearMap.fst ℂ A B)) (fun x hx i =>
      ⟨_,basic V W ((T.graph_mem (p := (x,T.f x))).mpr ⟨hx,rfl⟩) yt i,rfl⟩)
  rw [mul_inv_cancel₀ nz] at full
  apply le_antisymm inc
  rintro ⟨x,s⟩ h
  obtain ⟨⟨u,v⟩,m,e⟩ := full (D.graph_mem.mp h).1
  change u = x at e
  subst u
  rwa [← D.anchor.faithful.unique (inc m) h]
theorem strip (v : StronglyRational V) (w : StronglyRational W)
    (c : Cycle g z n) (nz : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1) (rb : b^n = 1) :
    Strip g z (D.graph 1) a b T.graph :=
  T.strip_of_self v.toStronglyFinite.vacuum_ne_zero v.selfDual w c nz nb ra rb

end Transfer
#print axioms Transfer.strip
end MonsterRoute.Products
