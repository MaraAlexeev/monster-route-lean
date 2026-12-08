import CommonLabel
import ThreeProbes
import ThreeSupports

/-! One common action on all tests, from precisely the three sums on
isotropic supports. The three sums may be recognized as holomorphic
one-point functions on different extensions. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion
variable {p : ℕ} [Fact p.Prime] {I : Type}

def col (C : I → ℂ → Chart p) (z : ℂ) (i : I) := fourier (C i z)
def normalized (k : I → ℕ) (C : I → ℂ → Chart p) (z : ℂ) (i : I) : Chart p :=
  fun a j => C i (-z⁻¹) a j / z^(k i)
def shifted (k : I → ℕ) (C : I → ℂ → Chart p) (z : ℂ) (i : I) :=
  fourier (normalized k C z i)

theorem shift_eq (k : I → ℕ) (C : I → ℂ → Chart p) (z : ℂ) (i : I) (x : Plane p) :
    shifted k C z i x = col C (-z⁻¹) i x / z^(k i) := by
  simp only [shifted,normalized,col,fourier,traceRow,← mul_div_assoc,Finset.sum_div]

structure SupportLaws (k : I → ℕ) (C : I → ℂ → Chart p) : Prop where
  two : ∀ z ∈ upper, ∀ i j,
    diagTwo (C i z) (C j z) = diagTwo (normalized k C z i) (normalized k C z j)
  same : ∀ z ∈ upper, ∀ i j l,
    diagThree (C i z) (C j z) (C l z) =
      diagThree (normalized k C z i) (normalized k C z j) (normalized k C z l)
  add : ∀ z ∈ upper, ∀ i j l,
    planeThree (C i z) (C j z) (C l z) =
      planeThree (normalized k C z i) (normalized k C z j) (normalized k C z l)

structure TestData (k : I → ℕ) (C : I → ℂ → Chart p) : Prop where
  hol : ∀ i x, DifferentiableOn ℂ (fun z => col C z i x) upper
  translation : ∀ i x z, z ∈ upper → col C (z+1) i x = col C z i (shear x)
  basis : ∃ O : Set ℂ, IsOpen O ∧ O.Nonempty ∧ O ⊆ upper ∧
    ∀ z ∈ O, ∀ x, ∃ w : Columns (col C z) (shifted k C z), w.val.1 = delta x

theorem simultaneous {k : I → ℕ} {C : I → ℂ → Chart p}
    (data : TestData k C) (law : SupportLaws k C) :
    ∃ g : Plane p ≃+ Plane p, TestLaw k (fun i x z => col C z i x) g := by
  obtain ⟨O,op,ne,sub,left⟩ := data.basis
  have localLaw (z : ℂ) (hz : z ∈ O) :
      ∃ g : Plane p ≃+ Plane p, ∀ i x, shifted k C z i x = col C z i (g x) := by
    have two (i j) : pair (col C z i) (col C z j) =
        pair (shifted k C z i) (shifted k C z j) := by
      rw [col,col,shifted,shifted,pair_table,pair_table,law.two z (sub hz)]
    apply span_tests (left z hz) (probes (left z hz) two) two
    · intro i j l
      simp only [col,shifted,point_table,law.same z (sub hz)]
    · intro i j l
      simp only [col,shifted,graph_table,law.add z (sub hz)]
  obtain ⟨g,e⟩ := common_label k (fun i x z => col C z i x) data.hol O op ne sub (by
    intro z hz
    obtain ⟨g,h⟩ := localLaw z hz
    exact ⟨g,fun i x => (shift_eq k C z i x).symm.trans (h i x)⟩)
  obtain ⟨z,hz⟩ := ne
  exact ⟨g,fun a b eq => separate (left z hz) a b (fun i => eq i z (sub hz)),e,data.translation⟩

#print axioms simultaneous
end MonsterRoute.Three
