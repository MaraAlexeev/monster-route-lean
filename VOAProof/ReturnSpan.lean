import ReturnWeights

/-! A single nonzero return in the correct phase forces the
coefficients on that rectangle to span the entire phase. -/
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


theorem return_span {e : ExtendsFixed g W} (pos : 0 < n) (per : g^n = 1)
    (sv : V.IsSimple) (na : a ≠ 0) (row : Row s r)
    (fixedRange : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    {y x q} (hy : y ∈ part z b) (hx : r x = a • x)
    (az : Z.val q y x ∈ part g a) (nz : Z.val q y x ≠ 0)
    (S : Submodule ℂ A)
    (all : ∀ p v w, v ∈ part z b → r w = a • w → Z.val p v w ∈ S) :
    part g a ≤ S := by
  rw [← one_mul a]
  apply phase_span sv pos per one_ne_zero na (one_pow n) az nz
  intro u hu j
  have fu := fixed.mp hu
  let t : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g fu⟩
  have ax : r (mode ((fixedRow s pos).YM t) j x) = a • mode ((fixedRow s pos).YM t) j x := by
    change r (mode (restrictedY s t) j x) = a • mode (restrictedY s t) j x
    rw [restricted_mode,row.lift.act,show t.val = u from rfl,fu,hx,map_smul]
  have by' (l : ℤ) : mode ((along e).YM t) l y ∈ part z b := by
    have h : e.f t ∈ part z 1 := fixed.mpr ((fixedRange _).mpr ⟨t,rfl⟩)
    change W.smul (e.f t) l y ∈ part z b
    simpa only [one_mul] using multiply h hy l
  have c := Z.property.commutator t y x j q
  change mode ((fixedSource g).YM t) j (Z.val q y x) ∈ S
  rw [sub_eq_iff_eq_add.mp c]
  refine S.add_mem ?_ (all _ _ _ hy ax)
  exact VOA.Huang.BottomRecovery.finsum_mem_submodule S _ fun l =>
    S.smul_mem _ (all _ _ _ (by' l) hx)

#print axioms return_span
end MonsterRoute.PowerSectors.Desc
end
