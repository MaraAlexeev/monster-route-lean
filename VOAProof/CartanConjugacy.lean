import CartanOrbit

/-! Join two Cartan subalgebras to the same regular element by
complex lines. Away from finitely many points conjugacy is locally
constant, hence constant. -/
noncomputable section
namespace MonsterRoute.Periodic
open Module LieAlgebra LieSubalgebra Filter Topology
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
set_option maxHeartbeats 1200000

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
theorem Conjugate.iff {H K : LieSubalgebra ℂ L} :
    Conjugate H K ↔ ∃ e : L ≃ₗ⁅ℂ⁆ L, ∀ x, e x ∈ K ↔ x ∈ H := by
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨e,fun x => ⟨?_,fun h => ⟨x,h,rfl⟩⟩⟩
    rintro ⟨y,hy,eq⟩
    exact (e.injective eq) ▸ hy
  rintro ⟨e,h⟩
  refine ⟨e,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x).mpr hx
  intro y hy
  exact ⟨e.symm y,(h _).mp (by rwa [e.apply_symm_apply]),e.apply_symm_apply y⟩

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
theorem Conjugate.trans {H K M : LieSubalgebra ℂ L} (a : Conjugate H K) (b : Conjugate K M) :
    Conjugate H M := by
  obtain ⟨e,h⟩ := Conjugate.iff.mp a
  obtain ⟨f,k⟩ := Conjugate.iff.mp b
  exact Conjugate.iff.mpr ⟨e.trans f,fun x => (k (e x)).trans (h x)⟩

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
theorem Conjugate.symm {H K : LieSubalgebra ℂ L} (a : Conjugate H K) : Conjugate K H := by
  obtain ⟨e,h⟩ := Conjugate.iff.mp a
  exact Conjugate.iff.mpr ⟨e.symm,fun x => by rw [← h,e.apply_symm_apply]⟩

private theorem to_regular (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (y : L) (hy : LieAlgebra.IsRegular ℂ y) : Conjugate H (engel ℂ y) := by
  obtain ⟨x,eq⟩ := cartan_as_engel H
  let v := y-x
  let U := {t : ℂ | LieAlgebra.IsRegular ℂ (t • v + x)}
  let A := fun t : ℂ => engel ℂ (t • v + x)
  have endpt : (1 : ℂ) • v + x = y := by simp [v]
  have one : (1 : ℂ) ∈ U := show LieAlgebra.IsRegular ℂ _ from endpt.symm ▸ hy
  have start : A 0 = H := by simp [A,eq]
  have finish : A 1 = engel ℂ y := by unfold A; rw [endpt]
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ U → Conjugate H (A t) := by
    rw [← start]
    let : (engel ℂ ((0 : ℂ) • v + x)).IsCartanSubalgebra := by
      rw [zero_smul,zero_add,eq]; infer_instance
    exact local_conjugate x v 0
  obtain ⟨t,ht,h⟩ : ∃ t ∈ U, Conjugate H (A t) := by
    by_contra! bad
    apply infinite_of_mem_nhds (0 : ℂ) near
    exact (irregular_finite x v 1 one).subset fun r hr hu => bad r hu (hr hu)
  rw [← finish]
  apply h.trans
  apply (regular_connected x v 1 one).induction₂ (fun u w => Conjugate (A u) (A w))
    ?_ (fun _ _ _ _ _ _ => Conjugate.trans) (fun _ _ _ _ => Conjugate.symm) ht one
  intro u hu
  let := regular_cartan _ hu
  filter_upwards [self_mem_nhdsWithin,(local_conjugate x v u).filter_mono nhdsWithin_le_nhds]
    with r hr he
  exact he hr

theorem cartan_conjugacy (H K : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    [K.IsCartanSubalgebra] : ∃ e : L ≃ₗ⁅ℂ⁆ L, ∀ x, e x ∈ K ↔ x ∈ H := by
  obtain ⟨y,hy⟩ := LieAlgebra.exists_isRegular ℂ L
  exact Conjugate.iff.mp ((to_regular H y hy).trans (to_regular K y hy).symm)

#print axioms cartan_conjugacy
end MonsterRoute.Periodic
