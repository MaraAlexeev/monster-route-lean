import OrdinaryGrades
import OrdinaryComparison

/-! The ordinary model of the tensor unit supplies the neutral
inclusion, even when the chosen carrier differs from the VOA. -/
noncomputable section
namespace MonsterRoute.RowSum
open VOA VOA.VertexOperatorAlgebra Module Canonical Canonical.ZhuTest
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {N : ℕ} [NeZero N] {M : ZMod N → LWModule W}

omit [NeZero N] in
theorem ground_of_unit (s : W.IsSimple) (ir : (M 0).IsIrreducibleLW) (u : HasVacuum (M 0))
    (int : ∀ i, ∃ d : ℤ, (M i).h=d) (pos : ∀ i, i ≠ 0 → 0 < (M i).h.re) :
    Nonempty (Ground M) := by
  obtain ⟨x,nx,h⟩ := u
  let T := (M 0).isMod.toWeakModule
  let f := ModuleVacuum.create T x
  have t : Intertwines T f := ModuleVacuum.intertwines (T:=T) h
  have nz : LinearMap.range f ≠ ⊥ := by
    intro e
    exact nx (e.le ⟨W.vacuum,(T.act_vacuum (-1) x).trans (by simp)⟩)
  have onto : LinearMap.range f = ⊤ := (ir.2 t.image).resolve_left nz
  exact ⟨⟨LinearEquiv.ofBijective f ⟨t.injective s nz,LinearMap.range_eq_top.mp onto⟩,
    t,s.vacuum_ne_zero,int,pos⟩⟩

#print axioms ground_of_unit
end MonsterRoute.RowSum
