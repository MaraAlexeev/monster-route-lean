import ShiftSelection

/-! A concrete sufficient criterion for the order-30 edge. The lift,
its covariance, the integral and non-generator selection rules, and
existence of a positive lowest weight are consequences. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.LatGen VOA.Moonshine Neighbour

private theorem supported_lowest {i : ℕ} (hi : 0 < i) (lt : i < 30)
    (T : TwistedModule (principalShift ^ i) 30 FockSpace)
    (supp : WeightSupport (30-i) T.weight)
    (realized : ∃ w, T.weight w ≠ ⊥) :
    ∃ a : ℕ, 0 < a ∧ T.weight ((a:ℂ)/30) ≠ ⊥ ∧
      ∀ w, T.weight w ≠ ⊥ → ∃ d : ℕ, w = (a:ℂ)/30 + (d:ℂ)/30 := by
  classical
  have read (w) (ne : T.weight w ≠ ⊥) : ∃ a : ℕ, 0 < a ∧ w = (a:ℂ)/30 := by
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have ex : ∃ x, coordEα triple x v ≠ 0 := by
      by_contra! h
      exact nv (eq_zero_of_coordEα triple h)
    obtain ⟨x,hx⟩ := ex
    obtain ⟨d,rfl⟩ := supp w v hv x hx
    have p := ticks_pos (i := 30-i) (by omega) (by omega) x d
    exact ⟨(ticks (30-i) x d).toNat,by omega,by rw [← Int.cast_natCast,Int.toNat_of_nonneg p.le]⟩
  have ex : ∃ a : ℕ, 0 < a ∧ T.weight ((a:ℂ)/30) ≠ ⊥ := by
    obtain ⟨w,h⟩ := realized
    obtain ⟨a,p,rfl⟩ := read w h
    exact ⟨a,p,h⟩
  refine ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,?_⟩
  intro w ne
  obtain ⟨a,p,rfl⟩ := read w ne
  have le := Nat.find_min' ex (m := a) ⟨p,ne⟩
  exact ⟨a-Nat.find ex,by rw [Nat.cast_sub le]; ring⟩

/-- Data still needed in a Fock construction. There is no choice of
lift or selection convention left in these hypotheses. -/
def FockAt (i : ℕ) : Prop :=
  ∃ (T : TwistedModule (principalShift ^ i) 30 FockSpace)
    (p : LatModuleGen leech →ₗ[ℂ] FockSpace),
    (∀ S : Submodule ℂ FockSpace, (∀ u j x, x ∈ S → T.YM u j x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
    ShiftedZero T ∧ WeightSupport (30-i) T.weight ∧
    (∀ u j x, p (leechVOA.smul (shiftEmbedding.f u) j x) = T.YM u.val (30*j) (p x)) ∧
    (∀ x, p (leechDual x) = ((zeta : ℂ)⁻¹)^i • p x) ∧
    (∀ x, leechDual x = ((zeta : ℂ)⁻¹)^i • x → p x = 0 → x = 0) ∧
    LinearMap.range p = glued (30-i)

theorem shift_of_fock (h : ∀ i, 0 < i → i < 30 → FockAt i) : ShiftSectors := by
  refine ⟨_,zeta_primitive.inv,?_⟩
  intro i hi lt
  obtain ⟨T,p,simple,z,supp,act,eq,inj,ran⟩ := h i hi lt
  have act' : ∀ u j x, p (leechVOA.smul (shiftEmbedding.f u) j x) =
      T.YM u.val (((30:ℕ):ℤ)*j) (p x) := by simpa only [Nat.cast_ofNat] using act
  have integral := range_integral shiftEmbedding T p act'
  obtain ⟨x,hx,nx⟩ := dual_eigen (30-i)
  have power : (zeta : ℂ)^(30-i) = (zeta : ℂ)⁻¹ ^ i := by
    rw [pow_sub₀ _ (zeta_primitive.ne_zero (by decide)) (by omega : i ≤ 30),zeta_primitive.pow_eq_one,
      one_mul,inv_pow]
  rw [power] at hx
  have nz : p x ≠ 0 := fun e => nx (inj _ hx e)
  refine ⟨FockSpace,inferInstance,inferInstance,T,p,simple,?_,act',eq,inj,⟨x,hx,nz⟩,integral,?_⟩
  · have real : ∃ w, T.weight w ≠ ⊥ := by
      by_contra! zero
      have m := integral (show p x ∈ LinearMap.range p from ⟨x,rfl⟩)
      simp only [zero,iSup_bot,Submodule.mem_bot] at m
      exact nz m
    simpa only [Nat.cast_ofNat] using supported_lowest hi lt T supp real
  · rw [ran] at integral ⊢
    exact selected_of_support T lt.le z supp integral

#print axioms shift_of_fock
end MonsterRoute.Canonical
