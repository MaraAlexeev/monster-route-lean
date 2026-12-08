import LeechEnergy

/-! The complex action on the 24 currents is the scalar extension
of the integral action on lattice charges. In particular its trace
is an integer, in any eigenframe. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie
open Fractional Module Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "C" => leechVOA.grading 1
local notation "Λ" => leech.carrier

def integralCurrent : Λ →+ C where
  toFun a := ⟨hSt leech a,hSt_mem_gradingLatGen leech a⟩
  map_zero' := Subtype.ext (hSt_zero leech)
  map_add' a b := Subtype.ext (hSt_add leech a b)

theorem integral_basis (b : Basis Axis ℤ Λ) :
    ∃ d : Basis Axis ℂ C, (∀ i, d i = integralCurrent (b i)) ∧
      ∀ x i, d.repr (integralCurrent x) i = (b.repr x i : ℂ) := by
  let v i := integralCurrent (b i)
  let S := Submodule.span ℂ (Set.range v)
  have expand (x : Λ) : ∑ i, (b.repr x i : ℂ) • v i = integralCurrent x := by
    have t := congrArg integralCurrent (b.sum_repr x)
    simpa only [map_sum,map_zsmul,Int.cast_smul_eq_zsmul] using t
  have inc (x) : integralCurrent x ∈ S := by
    rw [← expand x]
    exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have incl : leechVOA.grading 1 ≤ S.map (leechVOA.grading 1).subtype := by
    apply Lifts.currents.trans
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_,inc x,rfl⟩
  have top : ⊤ ≤ S := by
    intro x _
    obtain ⟨y,hy,eq⟩ := incl x.property
    rwa [← (show y = x from Subtype.ext eq)]
  obtain ⟨F⟩ := leech_frame
  let d := basisOfTopLeSpanOfCardEqFinrank v top (finrank_eq_card_basis F.b).symm
  have app (i) : d i = v i := by simp [d]
  refine ⟨d,app,fun x i => ?_⟩
  have h := expand x
  simp_rw [← app] at h
  rw [← h]
  simp [Basis.repr_self, Finsupp.single_apply]

theorem trace_integral (g : Aut leechVOA) :
    ∃ z : ℤ, LinearMap.trace ℂ C (currentAction g).toLieHom.toLinearMap = (z:ℂ) := by
  let b := finBasisOfFinrankEq ℤ Λ leech_rank
  obtain ⟨d,h,repr⟩ := integral_basis b
  refine ⟨∑ i, b.repr (Lifts.image g (b i)) i,?_⟩
  rw [LinearMap.trace_eq_matrix_trace _ d,Matrix.trace,Int.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have eq (a) : (currentAction g) (integralCurrent a) = integralCurrent (Lifts.image g a) :=
    Subtype.ext (Lifts.on_current g a)
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,h]
  exact (congrArg (fun x => d.repr x i) (eq _)).trans (repr _ _)

theorem phase_trace {g : Aut leechVOA} {N : ℕ} (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i)) :
    ∃ z : ℤ, ∑ i, Fractional.root N ^ r i = (z:ℂ) := by
  obtain ⟨z,h⟩ := trace_integral g
  refine ⟨z,?_⟩
  rw [← h,LinearMap.trace_eq_matrix_trace _ F.b,Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have t := (ph i).2.2
  rw [← phase_eq,mem] at t
  have eq : (currentAction g).toLieHom.toLinearMap (F.b i) = Fractional.root N ^ r i • F.b i := Subtype.ext t
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,eq]
  simp

#print axioms trace_integral
#print axioms phase_trace
end MonsterRoute.Canonical
