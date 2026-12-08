import TwistBound
import GeneratorTest

/-! The set of actual destinations, up to conformal isomorphism, is
finite for each source symmetry. At Leech the lifts can be normalized,
and at Moonshine the group itself is finite. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical
set_option synthInstance.maxSize 4096

theorem transport_integral {B : Type} [AddCommGroup B] [Module ℂ B]
    (S : TwistedModule g N B) (f : M ≃ₗ[ℂ] B)
    (h : ∀ u k x, f (T.YM u k x) = S.YM u k (f x)) :
    (integral T).map f.toLinearMap = integral S := by
  rw [integral,integral,Submodule.map_iSup]
  apply iSup_congr
  intro i
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [weight_iff]
    change S.YM _ _ (f x) = _ • f x
    rw [← h,T.L0_weight _ _ hx,map_smul]
  · intro y hy
    refine ⟨f.symm y,?_,f.apply_symm_apply y⟩
    change f.symm y ∈ T.weight (i:ℂ)
    rw [weight_iff]
    apply f.injective
    rw [h,map_smul,f.apply_symm_apply,S.L0_weight _ _ hy]

theorem same_target {s t : Sample g N} (eq : Same s t)
    {Y Z : Obj} (hy : Good Y) (hz : Good Z)
    (p : usesFirst s.twist Y) (q : usesFirst t.twist Z) : point Y = point Z := by
  obtain ⟨f,h⟩ := eq
  obtain ⟨z,a,⟨D⟩⟩ := p
  apply unique_for_first t.twist hy hz _ q
  refine ⟨z,a,⟨⟨D.hn,D.period,D.primitive,D.base,f.toLinearMap.comp D.p,?_,?_,?_,?_,?_⟩⟩⟩
  · intro u i x
    simp only [LinearMap.comp_apply,D.intertwine,firstModes,LinearEquiv.coe_coe,h]
  · intro x
    rw [LinearMap.comp_apply,D.eigen,map_smul,LinearMap.comp_apply]
  · intro x hx zero
    exact D.inj x hx (f.injective (zero.trans (map_zero f).symm))
  · obtain ⟨x,hx,ne⟩ := D.live
    exact ⟨x,hx,fun e => ne (f.injective (e.trans (map_zero f).symm))⟩
  · rw [LinearMap.range_comp,D.range,transport_integral s.twist t.twist f h]

def targets (g : Aut V) (N : ℕ) : Set Point :=
  {y | ∃ Y, Good Y ∧ point Y = y ∧ ∃ e : ExtendsFixed g Y.V, Cyclic N e}

theorem sample_exists {y} (h : y ∈ targets g N) :
    ∃ s : Sample g N, ∃ Y, Good Y ∧ point Y = y ∧ usesFirst s.twist Y := by
  obtain ⟨Y,hy,rfl,e,cy⟩ := h
  obtain ⟨B,ad,mo,S,⟨ir,a,_,occ,all⟩,use⟩ := first_present (Y := Y) cy
  have low : Bottom S ((a:ℂ)/N) := by
    intro v hv
    obtain ⟨d,rfl⟩ := all v hv
    rw [Complex.add_re,show (d:ℂ)/N = ((d:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
  exact ⟨{carrier := B, twist := S, simple := ir, w := _, low := low, x := x, mem := hx, ne := ne},
    Y,hy,rfl,use⟩

theorem finite_targets (cof : C2Cofinite V) (g : Aut V) (N : ℕ) : (targets g N).Finite := by
  classical
  by_contra inf
  obtain ⟨B,bound⟩ := uniform cof
  obtain ⟨s,inc,card⟩ := Set.Infinite.exists_subset_card_eq inf (B+1)
  choose D Y good label first using fun i : s => sample_exists (g := g) (N := N) (inc i.property)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨_,_,_,_,cy⟩ := inc hi
  have pos := cy.1
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  let r := (Fintype.equivFin (↥s)).symm
  have t := bound (by omega : 0 < N) per (fun i => D (r i)) (fun i j h =>
    r.injective (Subtype.ext ((label (r i)).symm.trans
      ((same_target h (good _) (good _) (first _) (first _)).trans (label (r j))))))
  rw [Fintype.card_fin,Fintype.card_coe,card] at t
  omega

end MonsterRoute.Fractional

namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Actual current-free neighbors of both known theories, across all orders. -/
def candidates : Set Point :=
  {y | Quiet y ∧ ∃ n, Edge leechPoint n y ∨ Edge moonPoint n y}

theorem finite_candidates : candidates.Finite := by
  let _ := ConwayNorton.M8.finite_autVnat
  have l := leechReps_finite.biUnion fun k _ => finite_targets leech_good.2.1.c2Cofinite k (orderOf k)
  have r := Set.finite_iUnion fun k : Aut VnatVOA => finite_targets moon_good.2.1.c2Cofinite k (orderOf k)
  apply (l.union r).subset
  rintro y ⟨q,n,s|s⟩
  · obtain ⟨k,hk,_,Y,hy,eq,e,cy⟩ := concrete_leech s q
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨k,hk,Y,hy,eq,e,by rw [cy.2.1]; exact cy⟩)
  · obtain ⟨Y,hy,eq,k,e,cy⟩ := concrete_source (X := pack VnatVOA) s
    have t : Cyclic (orderOf k) e := cy.2.1.symm ▸ cy
    exact Or.inr (Set.mem_iUnion.mpr ⟨k,Y,hy,eq,e,t⟩)

theorem candidates_eq : candidates = {moonPoint} ↔ FurtherNeighbors := by
  constructor
  · intro h
    have t (y) (p : y ∈ candidates) : y = moonPoint := by rwa [h,Set.mem_singleton_iff] at p
    exact ⟨fun _ s q => t _ ⟨q,_,Or.inl s⟩,fun s q => t _ ⟨q,_,Or.inr s⟩⟩
  intro h
  apply Set.ext
  intro y
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨q,n,s|s⟩
    · by_cases e : n = 2
      · subst n
        exact inversion_unique_neighbor s q
      exact h.leech (by have := s.order; omega) s q
    exact h.moon s q
  · rintro rfl
    exact ⟨quiet_iff.mpr VnatVOA_grading_one,2,Or.inl second_edge⟩

theorem full_of_singleton {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : candidates = {moonPoint}) : Goal G := full_of_neighbors iso (candidates_eq.mp h)

#print axioms Fractional.same_target
#print axioms Fractional.finite_targets
#print axioms finite_candidates
#check finite_candidates
#print axioms candidates_eq
#print axioms full_of_singleton
#check full_of_singleton
end MonsterRoute.Canonical
