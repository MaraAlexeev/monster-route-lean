import AllSpectra

/-! A current-free Leech move forces the generator twist to start
strictly above weight one. Even a hypothetical spectrum with a gap
straddling one is excluded. No list of Conway classes is assumed. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

variable {g : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

theorem bounds (cy : Cyclic N e) (quiet : Y.quiet)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i))
    {a : ℕ} (b : Balance N a r) :
    N < a ∧ a ≤ N+5 ∧ a ≤ 2*N ∧ N ≤ 78 ∧ ∃ i, r i = 1 := by
  have pn := lt_trans zero_lt_one cy.1
  obtain ⟨ds,eq,sorted,dv,sz,per⟩ :=
    whole_spectrum pn cy.2.1 (Lifts.free_of_quiet e quiet) F r ph
  have chk : checkEnergy hint ds = true := by
    have t := tree_sound 24 2 [] ds sorted
      (fun d hd => ⟨(dv d hd).1,(dv d hd).1⟩) sz.le sz.le (by rw [sz]; exact exhausted)
    exact t
  obtain ⟨a',_,b',v⟩ := turn_test cy quiet leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge F r ph
  have same : a = a' := by
    unfold Balance at b b'
    have pos : 0 < (4:ℤ)*N := by omega
    exact Int.ofNat_injective (mul_left_cancel₀ pos.ne' (b.trans b'.symm))
  subst a'
  exact checked_gap pn (fun d hd => (dv d hd).2) per (fun i => (ph i).2.1)
    eq b v (passes_of_angles pn F r (fun i => (ph i).2.2)) chk

theorem above_one (cy : Cyclic N e) (quiet : Y.quiet)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i))
    {a : ℕ} (b : Balance N a r) : N < a :=
  (bounds cy quiet F r ph b).1

/-- This applies even to another model of the generator twist with
the indicated lowest weight. No identification of twisted modules
or assumption on the dimension of the bottom space is needed. -/
theorem strict_energy (cy : Cyclic N e) (quiet : Y.quiet)
    {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g N M)
    {a : ℕ} (low : Fractional.Bottom T ((a:ℂ)/N)) (live : T.weight ((a:ℂ)/N) ≠ ⊥) :
    N < a := by
  obtain ⟨F,r,_,ph,_⟩ := leech_spectrum cy quiet
  have pn := lt_trans zero_lt_one cy.1
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  exact above_one cy quiet F r ph (balance T pn per F leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge r ph low live)

/-- Every occupied level of every eligible generator twist lies
strictly above one. -/
theorem no_massless (cy : Cyclic N e) (quiet : Y.quiet)
    {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g N M)
    (ok : eligibleFirst T) (w : ℂ) (live : T.weight w ≠ ⊥) : 1 < w.re := by
  obtain ⟨_,a,_,occ,all⟩ := ok
  have low : Fractional.Bottom T ((a:ℂ)/N) := by
    intro v hv
    obtain ⟨d,rfl⟩ := all v hv
    rw [Complex.add_re,show (d:ℂ)/N = ((d:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  have gt := strict_energy cy quiet T low occ
  apply lt_of_lt_of_le _ (low w live)
  rw [show (a:ℂ)/N = ((a:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
  have pn : 0 < (N:ℝ) := by exact_mod_cast lt_trans zero_lt_one cy.1
  rw [one_lt_div pn]
  exact_mod_cast gt

#print axioms bounds
#print axioms above_one
#print axioms strict_energy
#print axioms no_massless
#check strict_energy
#check no_massless
end MonsterRoute.Canonical.Quartic
