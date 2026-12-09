import ThreeSpan
import ThreeRelations
import Mathlib.Analysis.Analytic.Uniqueness

/-! A finite choice of permutations on an open set gives a single
permutation on the whole upper half-plane. Each failed candidate can
be discarded on a smaller open set. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion Filter Topology Set

theorem fixed_choice {J I : Type} (f g : J → I → ℂ → ℂ)
    (hf : ∀ j i, DifferentiableOn ℂ (f j i) upper)
    (hg : ∀ j i, DifferentiableOn ℂ (g j i) upper)
    (s : Finset J) (O : Set ℂ) (op : IsOpen O) (ne : O.Nonempty) (sub : O ⊆ upper)
    (cover : ∀ z ∈ O, ∃ j ∈ s, ∀ i, f j i z = g j i z) :
    ∃ j ∈ s, ∀ i z, z ∈ upper → f j i z = g j i z := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty =>
    obtain ⟨z,hz⟩ := ne
    obtain ⟨j,hj,_⟩ := cover z hz
    simp at hj
  | @insert j s _ ih =>
    by_cases ok : ∀ i z, z ∈ O → f j i z = g j i z
    · refine ⟨j,Finset.mem_insert_self _ _,fun i z hz => ?_⟩
      obtain ⟨w,hw⟩ := ne
      exact ((hf j i).analyticOnNhd open_upper).eqOn_of_preconnected_of_eventuallyEq
        ((hg j i).analyticOnNhd open_upper) upper_connected (sub hw)
        (Filter.eventually_of_mem (op.mem_nhds hw) (ok i)) hz
    push Not at ok
    obtain ⟨i,z,hz,bad⟩ := ok
    have ct := ((hf j i).continuousOn.continuousAt (open_upper.mem_nhds (sub hz))).sub
      ((hg j i).continuousOn.continuousAt (open_upper.mem_nhds (sub hz)))
    obtain ⟨V,inc,ov,hv⟩ := mem_nhds_iff.mp
      (inter_mem (op.mem_nhds hz) (ct.eventually_ne (sub_ne_zero.mpr bad)))
    have below : V ⊆ O := fun _ h => (inc h).1
    obtain ⟨r,hr,e⟩ := ih V ov ⟨z,hv⟩ (below.trans sub) (by
      intro w hw
      obtain ⟨r,hr,e⟩ := cover w (below hw)
      rcases Finset.mem_insert.mp hr with rfl | m
      · exact False.elim ((inc hw).2 (sub_eq_zero.mpr (e i)))
      · exact ⟨r,m,e⟩)
    exact ⟨r,Finset.mem_insert_of_mem hr,e⟩

variable {p : ℕ} [Fact p.Prime] {I : Type}

def slash (k : I → ℕ) (F : I → Plane p → ℂ → ℂ) (z : ℂ) (i : I) (x : Plane p) :=
  F i x (-z⁻¹) / z^(k i)

theorem common_label (k : I → ℕ) (F : I → Plane p → ℂ → ℂ)
    (hol : ∀ i x, DifferentiableOn ℂ (F i x) upper)
    (O : Set ℂ) (op : IsOpen O) (ne : O.Nonempty) (sub : O ⊆ upper)
    (localLaw : ∀ z ∈ O, ∃ g : Plane p ≃+ Plane p, ∀ i x, slash k F z i x = F i (g x) z) :
    ∃ g : Plane p ≃+ Plane p, ∀ i x z, z ∈ upper → F i x (-z⁻¹) = z^(k i) * F i (g x) z := by
  classical
  let G := Plane p ≃+ Plane p
  let : Fintype G := Fintype.ofInjective (fun g : G => (g : Plane p → Plane p)) (by
    intro g h e
    exact AddEquiv.ext (congrFun e))
  let A (_g : G) (w : I × Plane p) (z : ℂ) := F w.1 w.2 (-z⁻¹)
  let B (g : G) (w : I × Plane p) (z : ℂ) := z^(k w.1) * F w.1 (g w.2) z
  have a (g : G) (w) : DifferentiableOn ℂ (A g w) upper := by
    have inv : DifferentiableOn ℂ (fun z => -z⁻¹) upper :=
      (differentiableOn_id.inv (fun _ hz => nz_upper hz)).neg
    exact (hol _ _).comp inv (fun _ hz => invert_mem hz)
  have b (g : G) (w) : DifferentiableOn ℂ (B g w) upper :=
    (differentiableOn_id.pow _).mul (hol _ _)
  obtain ⟨g,_,e⟩ := fixed_choice A B a b Finset.univ O op ne sub (by
    intro z hz
    obtain ⟨g,h⟩ := localLaw z hz
    refine ⟨g,Finset.mem_univ _,fun w => ?_⟩
    exact (div_eq_iff (pow_ne_zero _ (nz_upper (sub hz)))).mp (h w.1 w.2) |>.trans (mul_comm _ _))
  exact ⟨g,fun i x => e (i,x)⟩

#print axioms common_label
end MonsterRoute.Three
