import TraceTests
import SignRoute

/-! A comparison with a reference model of a Moonshine turn. It suffices
to place the first sector of the reference inside either known theory,
and match a finite list of normalized ground traces of fixed states. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Fractional Products Involutions
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

def fits {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ}
    (s : Sample g N) (W : VertexOperatorAlgebra B) : Prop :=
  Placement (fixedTheory g) (firstModes s.twist) (integral s.twist) N W

theorem fits_of_same {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} {s t : Sample g N}
    (eq : Same s t) {W : VertexOperatorAlgebra B} (p : fits t W) : fits s W := by
  obtain ⟨f,h⟩ := eq
  obtain ⟨z,b,J,q,per,pr,act,phase,y,hy,ne⟩ := p
  have m := transport_integral s.twist t.twist f h
  have into (x) (hx : x ∈ integral s.twist) : f x ∈ integral t.twist :=
    m.le (Submodule.mem_map_of_mem hx)
  refine ⟨z,b,J,q.comp f.toLinearMap,per,pr,?_,fun x hx => phase _ (into x hx),?_⟩
  · intro u i x hx
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,firstModes,h]
    exact act u i _ (into x hx)
  obtain ⟨x,hx,e⟩ := m.ge hy
  exact ⟨x,hx,by rw [LinearMap.comp_apply,e]; exact ne⟩

theorem fits_iff {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} {s : Sample g N}
    {Y Z : Obj} (hy : Good Y) (hz : Good Z) (use : usesFirst s.twist Y) :
    fits s Z.V ↔ point Y = point Z := by
  obtain ⟨_,_,⟨D⟩⟩ := use
  constructor
  · intro h
    exact same.mpr (D.identify hy.2.1 hz.2.1 h)
  intro h
  obtain ⟨j,bij⟩ := same.mp h
  exact D.place j bij

/-- The reference need not come with any higher twisted sectors. -/
def MoonTests (K : ℕ) : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬IsConj g moonSign →
    ∀ s : Sample g (orderOf g), ∀ Y : Obj, Good Y →
    (∃ e : ExtendsFixed g Y.V, Cyclic (orderOf g) e) → usesFirst s.twist Y →
    ∃ t : Sample g (orderOf g),
      readings g (K := K) s = readings g t ∧ (fits t leechVOA ∨ fits t VnatVOA)

theorem moon_tests_iff {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → VnatVOA.grading d ≤ O₂ VnatVOA) :
    MoonTests K ↔ ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬IsConj g moonSign → Recognized g := by
  constructor
  · intro tests g bound off Y hy quiet e cy
    -- Use the actual first sector of this construction, keeping its coordinates.
    obtain ⟨B,ad,mo,T,⟨ir,a,_,live,all⟩,p⟩ := first_present (Y := Y) cy
    have low : Bottom T ((a:ℂ)/orderOf g) := by
      intro v hv
      obtain ⟨k,rfl⟩ := all v hv
      rw [Complex.add_re,show (k:ℂ)/orderOf g = ((k:ℝ)/orderOf g : ℝ) by push_cast; rfl,
        Complex.ofReal_re]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
    let r : Sample g (orderOf g) :=
      {carrier := B, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz}
    obtain ⟨t,h,ref⟩ := tests g bound off r Y hy ⟨e,cy⟩ p
    have st := same_tests (by omega : 0 < orderOf g) (pow_orderOf_eq_one g) cut r t h
    rcases ref with l|m
    · have eq : point Y = leechPoint :=
        (fits_iff (s := r) hy leech_good p).mp (fits_of_same st l)
      exact (not_quiet_leech (eq ▸ quiet_iff.mpr quiet)).elim
    exact (fits_iff (s := r) hy moon_good p).mp (fits_of_same st m)
  intro recg g bound off s Y hy edge use
  obtain ⟨e,cy⟩ := edge
  refine ⟨s,rfl,?_⟩
  have step : Edge moonPoint (orderOf g) (point Y) := ⟨_,_,moon_good,hy,rfl,rfl,g,e,cy⟩
  have c := step.stays (second_edge.stays (first_edge.stays initial24))
  rcases classify_currents Y hy (c Y rfl hy.1) with ss|l|q
  · exact (quiet_blocks_ss step.order step.both.2 quiet_moon ss).elim
  · exact Or.inl ((fits_iff hy leech_good use).mpr (same.mpr l))
  exact Or.inr ((fits_iff hy moon_good use).mpr (recg g bound off Y hy q e cy))

#print axioms fits_of_same
#print axioms moon_tests_iff
end MonsterRoute.Canonical
