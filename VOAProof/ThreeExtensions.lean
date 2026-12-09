import ThreeTests
import HolomorphicInversion

/-! Only scalar trace decompositions on holomorphic extensions are
needed. Each is tested on the tensor of the indicated insertions. -/
noncomputable section
namespace MonsterRoute.Three
open VOA Canonical MonsterRoute.Torsion UpperHalfPlane

def Realized (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ E : Obj, StronglyRational E.V ∧ Holomorphic E.V ∧
    ∃ v ∈ sqWeightSpace E.V (n:ℂ), ∀ z : ℍ, f z = insertion E.V v z

theorem Realized.invert {n : ℕ} {f : ℂ → ℂ} (r : Realized n f) (z : ℂ) (hz : z ∈ upper) :
    f (-z⁻¹) = z^n * f z := by
  obtain ⟨E,s,h,v,hv,e⟩ := r
  let w : ℍ := ⟨z,hz⟩
  have a := insertion_S E.V s h n v hv w
  rw [← e, ← e, modular_S_smul, autFactor_eq_denom, ModularGroup.denom_S w] at a
  simpa [w,inv_neg] using a

variable {p : ℕ} [Fact p.Prime] {I : Type}

structure Extensions (k : I → ℕ) (C : I → ℂ → Chart p) : Prop where
  two : ∀ i j, Realized (k i+k j) (fun z => diagTwo (C i z) (C j z))
  same : ∀ i j l, Realized (k i+k j+k l) (fun z => diagThree (C i z) (C j z) (C l z))
  add : ∀ i j l, Realized (k i+k j+k l) (fun z => planeThree (C i z) (C j z) (C l z))

theorem Extensions.laws {k : I → ℕ} {C : I → ℂ → Chart p} (R : Extensions k C) :
    SupportLaws k C := by
  constructor
  · intro z hz i j
    have e := (R.two i j).invert z hz
    simp only [diagTwo,normalized,div_mul_div_comm,← Finset.sum_div,← pow_add]
    exact ((div_eq_iff (pow_ne_zero _ (nz_upper hz))).mpr
      (e.trans (mul_comm _ _))).symm
  · intro z hz i j l
    have e := (R.same i j l).invert z hz
    simp only [diagThree,normalized,div_mul_div_comm,← Finset.sum_div,← pow_add]
    exact ((div_eq_iff (pow_ne_zero _ (nz_upper hz))).mpr
      (e.trans (mul_comm _ _))).symm
  · intro z hz i j l
    have e := (R.add i j l).invert z hz
    simp only [planeThree,normalized,div_mul_div_comm,← Finset.sum_div,← pow_add]
    exact ((div_eq_iff (pow_ne_zero _ (nz_upper hz))).mpr
      (e.trans (mul_comm _ _))).symm

#print axioms Realized.invert
#print axioms Extensions.laws
end MonsterRoute.Three
