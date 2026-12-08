import EnergyReading
import OneTurn

/-! A lowest energy of one forces a return to Leech. For this
branch, the certificate only refers to the original algebra. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}

theorem unit_restores {a : Aut X.V} {e : ExtendsFixed a Y.V}
    (cy : Cyclic N e) (test : energy_test a N 1) : ¬ Y.quiet := by
  obtain ⟨s,z,b,⟨D⟩⟩ := first_sample (Y := Y) cy
  have per : a^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have eq := correct s per test
  have hx := s.mem
  rw [← eq] at hx
  obtain ⟨y,_,hy,ey⟩ := lift_level s.twist (Y := Y) D (d := 1) (x := s.x) (by simpa using hx)
  intro q
  rw [show Y.V.grading 1 = ⊥ from q,Submodule.mem_bot] at hy
  exact s.ne (ey.symm.trans (by rw [hy,map_zero]))

theorem unit_destination {g : Aut VnatVOA} (hy : Good Y)
    {e : ExtendsFixed g Y.V} (cy : Cyclic N e) (test : energy_test g N 1) :
    point Y = leechPoint := by
  have step : Edge moonPoint N (point Y) := ⟨_,_,moon_good,hy,rfl,rfl,g,e,cy⟩
  have c := step.stays (second_edge.stays (first_edge.stays initial24))
  rcases classify_currents Y hy (c Y rfl hy.1) with ss|l|q
  · exact (quiet_blocks_ss step.order step.both.2 quiet_moon ss).elim
  · exact same.mpr l
  exact (unit_restores (X := pack VnatVOA) (a := g) (e := e) (Y := Y) cy test q).elim

theorem sign_test (h : has_move moonSign) : energy_test moonSign 2 1 := by
  obtain ⟨Y,_,e,cy⟩ := h
  rw [sign_order] at cy
  obtain ⟨M,ad,mo,T,⟨ir,a,_,occ,all⟩,_⟩ := first_present (Y := Y) cy
  have low : Bottom T ((a:ℂ)/2) := by
    intro v hv
    obtain ⟨k,rfl⟩ := all v hv
    norm_num
    positivity
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
  norm_num at hx
  let s : Sample moonSign 2 :=
    {carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz}
  exact (energy_iff s (by decide) (sign_order ▸ pow_orderOf_eq_one moonSign)
    moon_good.2.1 moon_good.2.2 1).mpr (sign_bottom s a rfl).symm

def EnergyCases : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
    energy_test g (orderOf g) 1 ∨ ∃ s : Sample g (orderOf g), CircleFields s

theorem reference_of_energy (h : EnergyCases) : OneReference := by
  intro g b off real
  rcases h g b off real with t|⟨s,c⟩
  · obtain ⟨Y,hy,e,cy⟩ := real
    obtain ⟨s,u⟩ := first_sample (Y := Y) cy
    exact ⟨s,Or.inl ((fits_iff hy leech_good u).mpr (unit_destination hy cy t))⟩
  exact ⟨s,Or.inr c⟩

theorem full_of_energy {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications) (m : EnergyCases) : Goal G :=
  full_of_one iso l (reference_of_energy m)

#print axioms unit_destination
#check unit_destination
#print axioms sign_test
#print axioms full_of_energy
#check full_of_energy
end MonsterRoute.Canonical
