import TorsionLattice
import TorsionPairing

/-! Both modular substitutions for the normalized torsion values,
including reduction of arbitrary integer lifts of the residue labels.
At the origin the lattice sum has the formal value zero. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex
variable {p : ℕ} [hp : Fact p.Prime]

def normalizer : ℂ := (2 * Real.pi * I)^2

def sectionP (r : ZMod p) : ArrayFn p := fun z a b =>
  latticeSum z (((r*a).val*z+(r*b).val)/p) / normalizer

theorem choose_lifts {z : ℂ} (hz : z ∈ upper) (r a b : ZMod p)
    (m n : ℤ) (hm : (m : ZMod p) = r*a) (hn : (n : ZMod p) = r*b) :
    sectionP r z a b = latticeSum z ((m*z+n)/p) / normalizer := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((r*a).val : ℤ) m p).mp
    (by simpa using hm.symm)
  obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((r*b).val : ℤ) n p).mp
    (by simpa using hn.symm)
  have eu : (m : ℂ) - (r*a).val = p * (u : ℂ) := by exact_mod_cast hu
  have ev : (n : ℂ) - (r*b).val = p * (v : ℂ) := by exact_mod_cast hv
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have eq : ((m:ℂ)*z+n)/p = ((r*a).val*z+(r*b).val)/p + (u*z+v) := by
    field_simp
    linear_combination z * eu + ev
  rw [eq, shift_lattice hz]
  rfl

theorem section_T (r : ZMod p) (z : ℂ) (hz : z ∈ upper) (a b : ZMod p) :
    sectionP r (z+1) a b = sectionP r z a (b+a) := by
  rw [choose_lifts hz r a (b+a) (r*a).val ((r*b).val+(r*a).val)
    (by simp) (by simp [mul_add])]
  unfold sectionP
  rw [lattice_T]
  push_cast
  congr 3
  ring

theorem section_S (r : ZMod p) (z : ℂ) (hz : z ∈ upper) (a b : ZMod p) :
    sectionP r (-z⁻¹) a b = z^2 * sectionP r z b (-a) := by
  rw [choose_lifts hz r b (-a) (r*b).val (-((r*a).val : ℤ))
    (by simp) (by simp)]
  unfold sectionP
  push_cast
  have nz := nz_upper hz
  have ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [show ((r*a).val*(-z⁻¹)+(r*b).val)/p =
      (((r*b).val*z + -((r*a).val:ℂ))/p)/z by field_simp; ring,
      lattice_S nz, mul_div_assoc]

theorem section_weight (r : ZMod p)
    (hol : ∀ a b, DifferentiableOn ℂ (fun z => sectionP r z a b) upper) :
    WeightTwo (sectionP r) :=
  ⟨hol,section_S r,section_T r⟩

#print axioms choose_lifts
#print axioms section_T
#print axioms section_S
#print axioms section_weight
end MonsterRoute.Torsion
