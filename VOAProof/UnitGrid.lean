import OrbitRoute

/-! A single direction with phase 1/N fills every tick above the bottom.
The same description works for any irreducible model with a lowest
weight, even when that weight was not specified in advance. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} {g : Aut leechVOA}

theorem unit_grid (pn : 0 < N) (per : g^N = 1)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i))
    {a : ℕ} (b : Balance N a r) (one : ∃ i, r i = 1)
    {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g N M)
    {v : ℂ} (low : Bottom T v) (live : T.weight v ≠ ⊥) :
    v = (a:ℂ)/N ∧ ∀ w, T.weight w ≠ ⊥ ↔ ∃ k : ℕ, w = ((a+k:ℕ):ℂ)/N := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have eq := energy_formula T F pn per leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge r ph low live
  have cast : 4*(N:ℂ)*a = ∑ i, (r i:ℂ)*(N-r i) := by
    unfold Balance at b
    exact_mod_cast b
  rw [← cast] at eq
  have ev : v = (a:ℂ)/N := eq.trans (by field_simp)
  clear eq
  subst v
  refine ⟨rfl,fun w => ?_⟩
  rw [Fractional.spectrum T F r ph pn per leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge low live]
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨k,rfl⟩
  obtain ⟨i,hi⟩ := one
  exact ⟨List.replicate k i,by simp [hi]⟩

#print axioms unit_grid
end MonsterRoute.Canonical.Quartic
