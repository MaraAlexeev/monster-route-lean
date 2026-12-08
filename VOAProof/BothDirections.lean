import ReturnConsequences
import OutgoingProducts

/-! Use the very same rows, projections and phases for both directions. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


variable {e : ExtendsFixed g W} {pos : 0 < n} {per : g^n = 1}
    {data : ThreePoints F Q s r P z b}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}

theorem RowProducts.axes (law : RowProducts e z b F Q s r P pos per data Z)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ H, AxisData e z b s r P pos H := by
  have fix : ∀ u, z (e.f u) = e.f u := fun u => (fx _).mpr ⟨u,rfl⟩
  have pass := passage (e := e) pos pz nb rb law.row law.image law.act law.phase law.injective
  obtain ⟨H,eq,left⟩ := column_hom pos pz nb rb law.row law.image law.act law.phase
    law.injective fix
  refine ⟨H,pass,fix,law.act,?_,?_⟩
  · intro w
    have h : P w ∈ LinearMap.range P := ⟨w,rfl⟩
    rw [law.image,piece,End.mem_eigenspace_iff] at h
    simpa using h
  · intro w bw
    apply sub_eq_zero.mp
    apply law.injective _ (mem.mp ((part z b).sub_mem (eq _).1 bw))
    rw [map_sub,left _ ⟨w,rfl⟩,sub_self]

theorem RowProducts.directions (law : RowProducts e z b F Q s r P pos per data Z)
    (sv : V.IsSimple) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) (p : ℤ) :
    ∃ Y : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos),
      (∀ w (u : (orbifold (Subgroup.zpowers g)).carrier) (q : ℤ), Y.val (q:ℂ) w u.val = P (W.smul w q (e.f u))) ∧
      (∀ w v a, v ∈ part g a → ∀ q, Y.val q w v ≠ 0 →
        r (Y.val q w v) = a • Y.val q w v ∧ ∃ k : ℤ, q = (k:ℂ)/n) ∧
      ∀ j : Fin n, ∀ w ∈ part z b, w ≠ 0 → ∀ v ∈ part g (Fractional.root n^j.val), v ≠ 0 →
        (∃ q, Y.val q w v ≠ 0) ∧
        Submodule.span ℂ {x | ∃ (k : ℤ) (y : B) (u : A),
          y ∈ part z b ∧ u ∈ part g (Fractional.root n^j.val) ∧
          x = Y.val ((k:ℂ)/n) y u} = piece s r j := by
  obtain ⟨_,axis⟩ := law.axes pz nb rb fx
  exact ⟨outgoing axis per p,outgoing_axis axis per p,fun _ _ _ av _ =>
    outgoing_support axis per p av,fun j _ bw nw _ av nv =>
    ⟨outgoing_live axis per sv p j bw nw av nv,outgoing_span axis per sv p j bw nw av nv⟩⟩

#print axioms RowProducts.directions
end MonsterRoute.PowerSectors.Desc
end
