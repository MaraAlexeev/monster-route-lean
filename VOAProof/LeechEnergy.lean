import TurnTest

/-! A necessary test using only the 24 phases on Leech currents. At
the largest possible ground weight, recognition follows from inversion. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie HeisenbergN
open Fractional Module
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open VOA.Moonshine.AutMonster
variable {g : Aut leechVOA} {N : ℕ} {Y : Obj}

theorem leech_frame : Nonempty (Frame leechVOA) := by
  apply frame_exists leechVOA leech_good.2.1 leech_comm
  have t := leech_dims 1
  rw [coeff_one_JShift,sub_zero,ite_eq_left rfl] at t
  change Thermal.dims leechVOA 1 = 24
  exact_mod_cast t

private theorem action_faithful (h : ∀ x ∈ leechVOA.grading 1, g x = x) :
    Lifts.action g = 1 := by
  apply LinearEquiv.ext
  intro a
  have eq := Lifts.on_current g a
  rw [h _ (hSt_mem_gradingLatGen leech a)] at eq
  change Lifts.image g a = a
  apply Lifts.separates
  intro t
  apply smul_left_injective ℂ leech_good.1
  have k (b) := lattice_current_pair leech leech_even leech_posDef t b 1 (by decide)
  simp at k
  exact (k (Lifts.image g a)).symm.trans (by rw [← eq]; exact k a)

def SpectrumTest (g : Aut leechVOA) (N : ℕ) : Prop :=
  ∃ (F : Frame leechVOA) (r : Axis → ℕ) (a : ℕ),
    (∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i)) ∧
    0 < a ∧ Balance N a r ∧ AvoidsOne N a r ∧ 2*a ≤ 3*N ∧ (2*a = 3*N ↔ N = 2)

theorem leech_spectrum {e : ExtendsFixed g Y.V} (cy : Cyclic N e) (q : Y.quiet) :
    SpectrumTest g N := by
  have pos : 0 < N := lt_trans zero_lt_one cy.1
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have free : FreeCurrents g := by
    intro x hx fix
    by_contra nz
    exact fixed_survives e hx nz fix q
  obtain ⟨F⟩ := leech_frame
  obtain ⟨G,r,ph⟩ := eigenframe F pos per free
  obtain ⟨a,h,b,v⟩ := turn_test cy q leech_good.2.1 leech_good.2.2 leechVOA_centralCharge G r ph
  obtain ⟨le,iff⟩ := Fractional.ceiling pos b
  refine ⟨G,r,a,ph,h,b,v,le,?_,?_⟩
  · intro eq
    have t := action_faithful (square_on_currents pos G r ph (iff.mp eq))
    rw [map_pow] at t
    have u := (Lifts.period (Lifts.free_of_quiet e q) 2).mpr t
    have dvd := orderOf_dvd_of_pow_eq_one u
    rw [cy.2.1] at dvd
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    have := cy.1
    omega
  · intro eq
    apply iff.mpr
    intro i
    obtain ⟨p,l,_⟩ := ph i
    omega

theorem spectrum_reduction : FurtherNeighbors ↔
    (∀ g : Aut leechVOA, g ∈ leechReps → 3 ≤ orderOf g → SpectrumTest g (orderOf g) → Recognized g) ∧
    (∀ g : Aut VnatVOA, 2 ≤ orderOf g → Recognized g) := by
  rw [finite_reduction]
  constructor
  · exact fun h => ⟨fun g m k _ => h (.inl ⟨g,m,k⟩),fun g k => h (.inr ⟨g,k⟩)⟩
  rintro ⟨l,m⟩ (⟨g,h,k⟩|⟨g,k⟩)
  · intro Y hy q e cy
    exact l g h k (leech_spectrum (Y := Y) cy q) Y hy q e cy
  · exact m g k

#print axioms leech_frame
#print axioms leech_spectrum
#check leech_spectrum
#print axioms spectrum_reduction
#check spectrum_reduction
end MonsterRoute.Canonical
