import ChooseTwist
import CoefficientRoute

/-! One may choose a convenient irreducible lowest-weight twist for each
realized Leech turn. No comparison with the construction's own twist is
required. The two choices need not be presented on the same space. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def realized (g : Aut leechVOA) : Prop :=
  ∃ Y : Obj, Good Y ∧ Y.quiet ∧ ∃ e : ExtendsFixed g Y.V, Cyclic (orderOf g) e

def oneReading (g : Aut leechVOA) : Prop :=
  ∃ (s : Sample g (orderOf g)) (d : ℤ) (x : s.carrier) (f : s.carrier →ₗ[ℂ] ℂ),
    ((orderOf g).Prime → d = 2) ∧ x ∈ s.twist.weight (d:ℂ) ∧ f x = 1 ∧
    readInMoon s.twist d x f

theorem one_reading_iff (g : Aut leechVOA) : Recognized g ↔ (realized g → oneReading g) := by
  constructor
  · rintro recg ⟨Y,hy,q,e,cy⟩
    obtain ⟨B,ad,mo,T,el,use⟩ := first_present (Y := Y) cy
    obtain ⟨d,ok,x,f,hx,norm,r⟩ := (leech_coefficient g).mp recg T el ⟨Y,hy,q,⟨e,cy⟩,use⟩
    obtain ⟨ir,a,_,occ,all⟩ := el
    have low : Bottom T ((a:ℂ)/orderOf g) := by
      intro v hv
      obtain ⟨k,rfl⟩ := all v hv
      rw [Complex.add_re,show (k:ℂ)/orderOf g = ((k:ℝ)/orderOf g : ℝ) by push_cast; rfl,
        Complex.ofReal_re]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
    let s : Sample g (orderOf g) :=
      {carrier := B, twist := T, simple := ir, w := _, low := low, x := v, mem := hv, ne := nz}
    exact ⟨s,d,x,f,ok,hx,norm,r⟩
  intro test Y hy q e cy
  obtain ⟨s,d,x,f,_,hx,norm,r⟩ := test ⟨Y,hy,q,e,cy⟩
  exact (reading_iff s.twist hy (choose_twist q cy s) hx f norm).mp r

/-- Alternatively, a single actual Moonshine construction suffices for
a given turn, without enumerating all its possible sector data. -/
theorem one_construction_iff (g : Aut leechVOA) :
    Recognized g ↔ (realized g → moonPoint ∈ targets g (orderOf g)) := by
  constructor
  · rintro h ⟨Y,hy,q,e,cy⟩
    exact ⟨Y,hy,h Y hy q e cy,e,cy⟩
  intro h Y hy q e cy
  exact one_destination Y q cy ⟨Y,hy,rfl,e,cy⟩ (h ⟨Y,hy,q,e,cy⟩)

def OrbitCases : Prop :=
  (∀ g : Aut leechVOA, g ∈ leechReps → 3 ≤ orderOf g → SpectrumTest g (orderOf g) →
    realized g → oneReading g) ∧
  (∀ g : Aut VnatVOA, 2 ≤ orderOf g → coefficientTest g (fun _ => True))

theorem orbit_reduction : FurtherNeighbors ↔ OrbitCases := by
  rw [reading_reduction]
  exact and_congr (forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => (leech_coefficient g).symm.trans (one_reading_iff g)) Iff.rfl

theorem full_of_orbits {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : OrbitCases) : Goal G := full_of_neighbors iso (orbit_reduction.mpr h)

#print axioms one_reading_iff
#print axioms one_construction_iff
#print axioms orbit_reduction
#print axioms full_of_orbits
#check orbit_reduction
#check full_of_orbits
end MonsterRoute.Canonical
