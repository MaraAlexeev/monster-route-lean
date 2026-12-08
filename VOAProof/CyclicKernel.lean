import PrimitiveMatch

/-! In the centralizer of a periodic symmetry, fixing its invariant algebra
pointwise has exponent dividing the period. If a primitive sector is occupied,
the kernel consists exactly of the powers of that symmetry. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A : Type} [AddCommGroup A] [Module ℂ A]
  {V : VertexOperatorAlgebra A} {g h : Aut V} {n : ℕ} {a : ℂ}

private theorem eigen_on_part (pos : 0 < n) (per : g^n = 1)
    (nz : a ≠ 0) (root : a^n = 1) (occ : ∃ x ∈ part g a, x ≠ 0)
    (comm : Commute g h) :
    ∃ b : ℂ, ∃ y ∈ part g a, y ≠ 0 ∧ y ∈ part h b := by
  have ex : ∃ d x, x ∈ V.grading d ∧ x ∈ part g a ∧ x ≠ 0 := by
    by_contra! no
    obtain ⟨x,hx,ne⟩ := occ
    exact ne (by_part pos per nz root (fun y => y = 0) no
      (fun _ _ p q => by rw [p,q,add_zero]) hx)
  obtain ⟨d,x,hx,px,ne⟩ := ex
  let S := V.grading d ⊓ part g a
  let _ := V.finrank d
  let _ : FiniteDimensional ℂ S := FiniteDimensional.of_injective
    (Submodule.inclusion (show S ≤ V.grading d from inf_le_left)) (Submodule.inclusion_injective _)
  let _ : Nontrivial S := ⟨⟨⟨x,hx,px⟩,0,fun e => ne (congrArg Subtype.val e)⟩⟩
  let f := h.toLinearEquiv.toLinearMap.restrict (show ∀ y ∈ S, h y ∈ S by
    intro y hy
    refine ⟨h.map_grading hy.1,mem.mpr ?_⟩
    rw [← Aut.mul_apply,comm.eq,Aut.mul_apply,mem.mp hy.2,map_smul])
  obtain ⟨b,hb⟩ := Module.End.exists_eigenvalue f
  obtain ⟨y,hy,ny⟩ := hb.exists_hasEigenvector
  exact ⟨b,y.val,y.property.2,fun e => ny (Subtype.ext e),
    mem.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy))⟩

theorem kernel_scalars (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (nz : a ≠ 0) (root : a^n = 1) (occ : ∃ x ∈ part g a, x ≠ 0)
    (comm : Commute g h) (fix : ∀ x, g x = x → h x = x) :
    ∃ b : ℂ, b^n = 1 ∧ ∀ i : ℕ, part g (a^i) ≤ part h (b^i) := by
  obtain ⟨b,y,hy,ny,by'⟩ := eigen_on_part pos per nz root occ comm
  have inc (i : ℕ) : part g (a^i) ≤ part h (b^i) := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero]
      exact fun x hx => fixed.mpr (fix x (fixed.mp hx))
    | succ i ih =>
      rw [pow_succ,pow_succ]
      exact phase_span simple pos per (pow_ne_zero _ nz) nz
        (by rw [← pow_mul,mul_comm,pow_mul,root,one_pow]) hy ny _
        (fun _ hx j => multiply (ih hx) by' j)
  refine ⟨b,?_,inc⟩
  have t := inc n
  rw [root] at t
  exact smul_left_injective ℂ (vac_ne simple)
    ((mem.mp (t (fixed.mpr g.map_vacuum))).symm.trans
      (h.map_vacuum.trans (one_smul ℂ V.vacuum).symm))

theorem kernel_period (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (comm : Commute g h) (fix : ∀ x, g x = x → h x = x) : h^n = 1 := by
  have pr := Complex.isPrimitiveRoot_exp n pos.ne'
  have top := phases pos pr per (part (h^n) 1) (by
    intro i x hx
    by_cases ne : x = 0
    · rw [ne]; exact Submodule.zero_mem _
    obtain ⟨b,rb,inc⟩ := kernel_scalars simple pos per (pow_ne_zero i (pr.ne_zero pos.ne'))
      (by rw [← pow_mul,mul_comm i n,pow_mul,pr.pow_eq_one,one_pow]) ⟨x,hx,ne⟩ comm fix
    have t := inc 1
    rw [pow_one,pow_one] at t
    exact fixed.mpr (by rw [power (t hx),rb,one_smul]))
  exact Aut.ext (LinearEquiv.ext fun x => fixed.mp (show x ∈ part (h^n) 1 by rw [top]; trivial))

theorem kernel_power (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (pr : IsPrimitiveRoot a n) (occ : ∃ x ∈ part g a, x ≠ 0)
    (comm : Commute g h) (fix : ∀ x, g x = x → h x = x) :
    ∃ k < n, h = g^k := by
  let _ : NeZero n := ⟨pos.ne'⟩
  obtain ⟨b,rb,inc⟩ := kernel_scalars simple pos per (pr.ne_zero pos.ne') pr.pow_eq_one occ comm fix
  obtain ⟨k,lt,rfl⟩ := pr.eq_pow_of_pow_eq_one rb
  let K := LinearMap.ker (h.toLinearEquiv.toLinearMap - (g^k).toLinearEquiv.toLinearMap)
  have top := phases pos pr per K (by
    intro i x hx
    change h x - (g^k) x = 0
    rw [mem.mp (inc i hx),power hx,← pow_mul,mul_comm,pow_mul,sub_self])
  exact ⟨k,lt,Aut.ext (LinearEquiv.ext fun x => sub_eq_zero.mp (show x ∈ K by rw [top]; trivial))⟩

#print axioms kernel_period
#print axioms kernel_power
end MonsterRoute.Products
