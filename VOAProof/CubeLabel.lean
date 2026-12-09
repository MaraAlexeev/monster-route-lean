import CubeKernel
import CubePermutation
import ThreeExtensions

/-! A single additional holomorphic tensor cube suffices when the
original source is holomorphic. The third label is transposed only
in the indexing of summands. No mirror is used. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion Finset
variable {p : ℕ} [Fact p.Prime] {I : Type}

def mixed (A B C : Chart p) := diagThree A B (fun i j => C j i)

theorem mixed_table (A B C : Chart p) :
    mix altK (fourier A) (fourier B) (fourier C) = (p:ℂ) * ((p:ℂ) * mixed A B C) := by
  unfold mixed
  rw [← point_table]
  simp only [mix,altK_column,point,mul_sum,mul_left_comm (p:ℂ)]

structure Cube (k : I → ℕ) (C : I → ℂ → Chart p) : Prop where
  source : ∀ i, Realized (k i) (fun z => ∑ j, C i z 0 j)
  tensor : ∀ i j l, Realized (k i+k j+k l) (fun z => mixed (C i z) (C j z) (C l z))

variable {k : I → ℕ} {C : I → ℂ → Chart p}

theorem Cube.local_label (c : Cube k C) (z : ℂ) (hz : z ∈ upper)
    (left : ∀ x, ∃ w : Columns (col C z) (shifted k C z), w.val.1 = delta x) :
    ∃ g : Plane p ≃+ Plane p, ∀ i x, shifted k C z i x = col C z i (g x) := by
  have fix (i) : col C z i 0 = shifted k C z i 0 := by
    have e := (c.source i).invert z hz
    simp [col,shifted,fourier,traceRow,normalized,← sum_div]
    exact ((div_eq_iff (pow_ne_zero _ (nz_upper hz))).mpr (e.trans (mul_comm _ _))).symm
  have same (i j l) : mixed (C i z) (C j z) (C l z) =
      mixed (normalized k C z i) (normalized k C z j) (normalized k C z l) := by
    have e := (c.tensor i j l).invert z hz
    simp only [mixed,diagThree,normalized,div_mul_div_comm,← sum_div,← pow_add]
    exact ((div_eq_iff (pow_ne_zero _ (nz_upper hz))).mpr (e.trans (mul_comm _ _))).symm
  obtain ⟨σ,preserve,e⟩ := mix_permutation altK_left altK_right altK_detect left fix
    (fun i j l => by simp only [col,shifted,mixed_table,same])
  let t : Plane p ≃+ Plane p := ⟨σ,additive_of_altK σ preserve⟩
  refine ⟨t.symm, fun i x => ?_⟩
  change shifted k C z i x = col C z i (σ.symm x)
  simpa using e i (σ.symm x)

theorem Cube.label (c : Cube k C) (data : TestData k C) :
    ∃ g : Plane p ≃+ Plane p, TestLaw k (fun i x z => col C z i x) g := by
  obtain ⟨O,op,ne,sub,left⟩ := data.basis
  obtain ⟨g,e⟩ := common_label k (fun i x z => col C z i x) data.hol O op ne sub (by
    intro z hz
    obtain ⟨g,h⟩ := c.local_label z (sub hz) (left z hz)
    exact ⟨g,fun i x => (shift_eq k C z i x).symm.trans (h i x)⟩)
  obtain ⟨z,hz⟩ := ne
  exact ⟨g,fun a b eq => separate (left z hz) a b (fun i => eq i z (sub hz)),e,data.translation⟩

#print axioms mixed_table
#print axioms Cube.label
end MonsterRoute.Three
