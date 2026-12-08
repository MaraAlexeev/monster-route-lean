import StableCartan
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Analysis.Normed.Module.Connected

/-! Regular points on a complex line. The minimal Engel subalgebra
argument is Barnes's lemma as formalized in Mathlib's CartanExists. -/
noncomputable section
namespace MonsterRoute.Periodic
open Module LieAlgebra LieSubalgebra Filter Topology
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

private theorem engel_min (H : LieSubalgebra ℂ L) (x : L) (hx : x ∈ H)
    (sub : H ≤ engel ℂ x)
    (min : ∀ y ∈ H, finrank ℂ (engel ℂ x) ≤ finrank ℂ (engel ℂ y)) :
    ∀ y ∈ H, engel ℂ x ≤ engel ℂ y := by
  let X : {engel ℂ z | z ∈ H} := ⟨engel ℂ x,x,hx,rfl⟩
  have least : IsBot X := by
    apply engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans
      (Cardinal.infinite_iff.mp (inferInstance : Infinite ℂ))) H X sub
    rintro ⟨_,y,hy,rfl⟩ h
    change engel ℂ x ≤ engel ℂ y
    exact (LieSubalgebra.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_le (show (engel ℂ y).toSubmodule ≤
        (engel ℂ x).toSubmodule from h) (min y hy))).ge
  exact fun y hy => least ⟨engel ℂ y,y,hy,rfl⟩

theorem regular_cartan (x : L) (hx : LieAlgebra.IsRegular ℂ x) :
    (engel ℂ x).IsCartanSubalgebra := by
  refine ⟨isNilpotent_of_forall_le_engel _ ?_,normalizer_engel _ _⟩
  apply engel_min _ x (self_mem_engel _ _) le_rfl
  rw [(isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  exact fun y _ => rank_le_finrank_engel ℂ y

theorem cartan_as_engel (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ x : L, engel ℂ x = H := by
  classical
  have ex : ∃ n : ℕ, ∃ x ∈ H, finrank ℂ (engel ℂ x) = n := ⟨_,0,H.zero_mem,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec ex
  have sub : H ≤ engel ℂ x := by
    intro y hy
    have t : y ∈ zeroRootSubalgebra ℂ L H := by
      rwa [zeroRootSubalgebra_eq_of_is_cartan ℂ L H]
    exact (mem_engel_iff _ _ _).mpr ((mem_zeroRootSubalgebra ℂ L H y).mp t ⟨x,hx⟩)
  have min := engel_min H x hx sub (fun y hy => eq.le.trans (Nat.find_min' ex ⟨y,hy,rfl⟩))
  refine ⟨x,le_antisymm ?_ sub⟩
  conv_rhs => rw [← zeroRootSubalgebra_eq_of_is_cartan ℂ L H]
  intro y hy
  rw [mem_zeroRootSubalgebra]
  exact fun z => (mem_engel_iff _ _ _).mp (min z z.property hy)

theorem irregular_finite (x v : L) (t : ℂ) (ht : LieAlgebra.IsRegular ℂ (t • v + x)) :
    {u : ℂ | ¬ LieAlgebra.IsRegular ℂ (u • v + x)}.Finite := by
  have ex : ∃ p : Polynomial (Polynomial ℂ), ∀ u : ℂ,
      p.map (Polynomial.evalRingHom u) = (ad ℂ L (u • v + x)).charpoly :=
    ⟨_,fun u => engel_isBot_of_isMin.lieCharpoly_map_eval L x v u⟩
  obtain ⟨p,e⟩ := ex
  let q := p.coeff (LieAlgebra.rank ℂ L)
  have eq (u : ℂ) : LieAlgebra.IsRegular ℂ (u • v + x) ↔ q.eval u ≠ 0 := by
    rw [LieAlgebra.isRegular_def,← e,Polynomial.coeff_map]
    rfl
  have nz : q ≠ 0 := fun z => (eq t).mp ht (by rw [z,Polynomial.eval_zero])
  exact (Polynomial.finite_setOfPred_isRoot nz).subset fun u h => not_ne_iff.mp (mt (eq u).mpr h)

theorem regular_connected (x v : L) (t : ℂ) (ht : LieAlgebra.IsRegular ℂ (t • v + x)) :
    IsPreconnected {u : ℂ | LieAlgebra.IsRegular ℂ (u • v + x)} := by
  have a := (irregular_finite x v t ht).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  simpa only [Set.compl_ofPred,not_not] using a.isConnected.isPreconnected

#print axioms cartan_as_engel
#print axioms regular_cartan
#print axioms regular_connected
end MonsterRoute.Periodic
