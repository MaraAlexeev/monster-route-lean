import IntegralOrbit
import LineTurn

/-! The exact cyclic grading supplies all the hypotheses of the
restriction argument once every block is occupied. -/
noncomputable section
namespace MonsterRoute.Fractional.Column.Line
open VOA VOA.VertexOperatorAlgebra Products Products.Clifford Module
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A D : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra D}
    {N : ℕ} [NeZero N] (P : Line V N) {a : ℂ}

theorem phase_iff (r : IsPrimitiveRoot a N) (i : ZMod N) (x : A) :
    x ∈ part (P.turn r) (a^i.val) ↔ P.toBlocks.In i x := by
  refine ⟨fun h => ?_,P.eigen r⟩
  change P.p i x = x
  conv_rhs => rw [← P.total x]
  rw [Finset.sum_eq_single i]
  · intro k _ ne
    have t := P.projection r k x
    rw [mem.mp h,map_smul] at t
    by_contra nz
    have z := r.pow_inj i.val_lt k.val_lt (smul_left_injective ℂ nz t)
    exact ne (by rw [← ZMod.natCast_zmod_val k,← z,ZMod.natCast_zmod_val])
  · simp

def graded (j : Inclusion W V) (s : V.IsSimple)
    (base : ∀ x, P.p 0 x = x ↔ x ∈ LinearMap.range j.f)
    (live : ∀ i, ∃ x, P.p i x = x ∧ x ≠ 0) : Graded j (ZMod N) where
  part := fun i => LinearMap.range (P.p i)
  total := by
    apply top_unique
    intro x _
    rw [← P.total x]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun k => LinearMap.range (P.p k)) i) ⟨x,rfl⟩
  base := by
    ext x
    exact ⟨fun ⟨y,e⟩ => e ▸ (base _).mp (P.same 0 y),fun h => ⟨x,(base _).mpr h⟩⟩
  mul := by
    rintro i k _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ l
    exact ⟨_,P.product (P.same i x) (P.same k y) l⟩
  opposite := by
    intro i S h
    obtain ⟨x,m,n⟩ := live i
    have pos : 0 < N := NeZero.pos _
    have r := Fractional.primitive pos
    have nz (k : ZMod N) := pow_ne_zero k.val (r.ne_zero pos.ne')
    have rt : (Fractional.root N ^ (-i).val)^N = 1 := by
      rw [pow_right_comm,r.pow_eq_one,one_pow]
    apply phase_span s pos (P.period r) (nz (-i)) (nz i) rt (P.eigen r m) n S
    · intro u hu k
      exact h _ ⟨u,(P.phase_iff r _ _).mp hu⟩ _ ⟨x,m⟩ k
    · rw [← add_label r,neg_add_cancel,ZMod.val_zero,pow_zero]
      exact mem.mpr (by rw [one_smul,(P.turn r).map_vacuum])

#print axioms graded
end MonsterRoute.Fractional.Column.Line
