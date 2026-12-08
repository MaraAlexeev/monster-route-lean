import NormalizedReturns

/-! Consequences for arbitrary vectors. On the negative column of
an even-order move only one parity of the half-grid occurs. -/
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


variable {e : ExtendsFixed g W}

theorem half_support {s : Sample (g^i) (2*n)} {r : End ℂ s.carrier}
    (pos : 0 < n) (row : Row s r)
    (pz : z^(2*n) = 1) (nb : b ≠ 0) (rb : b^(2*n) = 1)
    (Z : IntertwiningOperator (along e) (fixedRow s (by omega)) (fixedSource g))
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = (-1:ℂ) • x)
    {q : ℂ} (live : Z.val q y x ≠ 0) :
    ∃ u : ℤ, q = (u:ℂ)/2 ∧ u % 2 = (i:ℤ) % 2 := by
  obtain ⟨m,h,w,d,hw,aw,nw,rfl⟩ := support_from_weights (by omega) row
    (by norm_num : (-1:ℂ) ≠ 0) (by rw [pow_mul]; norm_num) pz nb rb Z hy hx live
  obtain ⟨p,par,eq⟩ := half_indices pos row aw hw nw m
  exact ⟨p-2*d,by rw [eq]; ring,by omega⟩

variable {pos : 0 < n} {per : g^n = 1} {data : ThreePoints F Q s r P z b}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}

theorem RowProducts.spans (law : RowProducts e z b F Q s r P pos per data Z)
    (sv : V.IsSimple) (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (j : Fin n) {y x} (hy : y ∈ part z b⁻¹) (ny : y ≠ 0)
    (hx : x ∈ piece s r j) (nx : x ≠ 0) :
    Submodule.span ℂ {v | ∃ (u : ℤ) (t : B) (w : s.carrier),
      t ∈ part z b⁻¹ ∧ w ∈ piece s r j ∧ v = Z.val ((u:ℂ)/n) t w} =
      part g (Fractional.root n ^ j.val) := by
  have pr := Fractional.primitive pos
  have na := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have ra : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  have out := law.support _ na ra
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,t,w,bt,aw,rfl⟩
    by_cases ne : Z.val ((u:ℂ)/n) t w = 0
    · rw [ne]
      exact Submodule.zero_mem _
    exact (out t bt w (End.mem_eigenspace_iff.mp aw) _ ne).1
  obtain ⟨q,nq⟩ := law.live j y hy ny x hx nx
  have ax := End.mem_eigenspace_iff.mp hx
  apply return_span pos per sv na law.row fx Z hy ax (out y hy x ax q nq).1 nq
  intro p t w bt aw
  by_cases ne : Z.val p t w = 0
  · rw [ne]
    exact Submodule.zero_mem _
  obtain ⟨u,rfl⟩ := (out t bt w aw p ne).2
  exact Submodule.subset_span ⟨u,t,w,bt,End.mem_eigenspace_iff.mpr aw,rfl⟩

#print axioms half_support
#print axioms RowProducts.spans
end MonsterRoute.PowerSectors.Desc
end
