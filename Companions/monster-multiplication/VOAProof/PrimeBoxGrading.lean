import PrimeBoxArrows
import VOA.Core.DeformationLiftedModes
import WeightCoset

/-! Integral labels with positive weight away from the identity
give the conformal grading. The ordinary translation law already
acts on the whole sum. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Boxes
open VOA VOA.VertexOperatorAlgebra Module Gluing RowSum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [AddCommGroup G] [Fintype G] {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {L : G → LWModule V}

structure Spectrum (L : G → LWModule V) : Prop where
  simple : ∀ i, (L i).isMod.IsIrreducible
  integral : ∀ i w, (L i).isMod.weight w ≠ ⊥ → ∃ k : ℤ, w = k
  positive : ∀ i w, (L i).isMod.weight w ≠ ⊥ → w.re ≤ 0 → i = 0

omit [Fintype G] in
theorem Spectrum.offset (s : Spectrum L) (i j k : G) :
    ∃ d : ℤ, (0:ℂ) = (L i).h+(L j).h-(L k).h+d := by
  obtain ⟨a,ha⟩ := s.integral i _ (L i).realized
  obtain ⟨b,hb⟩ := s.integral j _ (L j).realized
  obtain ⟨c,hc⟩ := s.integral k _ (L k).realized
  refine ⟨c-a-b,?_⟩
  rw [ha,hb,hc]
  push_cast
  ring

def grade (L : G → LWModule V) (d : ℤ) := weight L d

theorem Spectrum.internal (s : Spectrum L) : DirectSum.IsInternal (grade L) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (RowSum.internal L)).1.comp (Int.cast_injective (α:=ℂ))),top_unique ?_⟩
  rw [← (RowSum.internal L).submodule_iSup_eq_top]
  apply iSup_le
  intro w
  by_cases h : weight L w = ⊥
  · rw [h];exact bot_le
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,q⟩ : ∃ i, x i ≠ 0 := Classical.byContradiction fun t =>
    n (funext fun i => Classical.byContradiction fun v => t ⟨i,v⟩)
  obtain ⟨d,rfl⟩ := s.integral i w (fun z => q (z.le (m i)))
  exact le_iSup (grade L) d

namespace Normalized
variable (A : Normalized L)

omit [Fintype G] in
theorem unit_grade (d : ℤ) (u : B) :
    A.unit u ∈ (L 0).isMod.weight d ↔ u ∈ V.grading d := by
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  have e : A.unit (V.L 0 u) = (L 0).isMod.act V.conformalVector 1 (A.unit u) :=
    A.act V.conformalVector 1 u
  refine ⟨fun h => A.unit.injective ?_,fun h => eigenvector_mem_weight _ ?_⟩
  · rw [e,map_smul]
    exact (L 0).isMod.L0_weight _ _ h
  · rw [h,map_smul] at e
    exact e.symm

omit [Fintype G] in
theorem low (s : Spectrum L) {d : ℤ} (le : d ≤ 0) {x} (m : x ∈ grade L d) :
    ∃ u ∈ V.grading d, x = A.base u := by
  obtain ⟨u,h⟩ := A.unit.surjective (x 0)
  refine ⟨u,(A.unit_grade d u).mp (h.symm ▸ m 0),funext fun i => ?_⟩
  change x i = put L 0 (A.unit u) i
  by_cases e : i=0
  · subst i
    rw [RowSum.same,h]
  rw [off L e]
  by_contra nz
  exact e (s.positive i d (fun z => nz (z.le (m i))) (by simpa using (show (d:ℝ) ≤ 0 by exact_mod_cast le)))

theorem shift {a b} (x : Space L) (hx : x ∈ grade L a) (y : Space L) (hy : y ∈ grade L b) (m : ℤ) :
    mode (A.Y x) m y ∈ grade L (a+b-m-1) := by
  rw [A.modes]
  change (∑ i, ∑ j, A.piece m i j (x i) (y j)) ∈ _
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  change put L (i+j) _ ∈ weight L ((a+b-m-1:ℤ):ℂ)
  push_cast
  exact put_weight L _ (Huang.FusionTop.mem_weight (A.op i j _ rfl).2 (hx i) (hy j) m)

theorem derivative (x : Space L) :
    A.Y (mode (A.Y (A.base V.conformalVector)) 0 x) = deriv (A.Y x) := by
  rw [A.field_neutral]
  funext p
  rw [deriv_apply,← Int.cast_smul_eq_zsmul ℂ]
  apply LinearMap.ext
  intro y
  rw [LinearMap.smul_apply]
  change (∑ i, ∑ j, A.piece (-p-1) i j ((L i).isMod.Lm1 (x i)) (y j)) =
    ((p+1:ℤ):ℂ) • ∑ i, ∑ j, A.piece (-(p+1)-1) i j (x i) (y j)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold piece
  rw [(A.op i j _ rfl).2.L_neg_one,LinearMap.smul_apply,map_smul]
  rw [show -((-p-1:ℤ):ℂ) = ((p+1:ℤ):ℂ) by push_cast;ring,
    show ((-p-1:ℤ):ℂ)-1 = ((-(p+1)-1:ℤ):ℂ) by push_cast;ring]

#print axioms Spectrum.internal
#print axioms derivative
end Normalized
end MonsterRoute.Canonical.Subdivision.Boxes
