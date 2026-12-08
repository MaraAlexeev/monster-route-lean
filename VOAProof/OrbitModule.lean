import AxisUnit
import OrbitJacobi

/-! An ordinary axis induces a genuine twisted module on every
invertible translate with the prescribed scalar monodromy. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Channels
universe v u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    (B : Axis A a R H) (F : Orbit A a R) {N : ℕ} {g : Aut H}

def Aligned (g : Aut H) (N : ℕ) : Prop :=
  ∀ j u, u ∈ g.twistedEigenspace N j → ∀ i, B.split.get i u ≠ 0 →
    F.char i = phase (-(j:ℂ)/N)

theorem support (pos : 0 < N) (match_phase : B.Aligned F g N)
    (j : ℕ) (u) (h : u ∈ g.twistedEigenspace N j) (k : ℤ)
    (ne : (k+j)%(N:ℤ) ≠ 0) : B.modes F N u k = 0 := by
  apply LinearMap.ext
  intro x
  rw [modes,Split.apply_modes]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases e : B.split.get i u = 0
  · rw [e,map_zero,LinearMap.zero_apply,map_zero]
  rw [F.op_zero _ _ _ _ _ (by
    rw [match_phase j u h i e];exact mt (phase_index pos j k).mp ne),map_zero]

theorem jacobi (c : C2Cofinite W) (pos : 0 < N) (match_phase : B.Aligned F g N)
    (j : ℕ) (u) (h : u ∈ g.twistedEigenspace N j) (v) (x : RowSum.Space F.row)
    (l k m : ℤ) (hk : (k+j)%(N:ℤ) = 0) :
    Identity H (B.modes F N) N u v x l k m := by
  apply B.split.assemble H (F.op) N pos
  intro i ne b t
  have r : i+b+t = i+(b+t) := add_assoc ..
  have w : b+(i+t) = i+(b+t) := add_left_comm ..
  exact B.split.on_pieces H (A.field a R) (F.op) N pos B.mul
    i b t (i+b) (b+t) (i+(b+t)) (i+t) rfl rfl r rfl rfl w _ _ _ _ _ _
    (F.jacobi c _ _ _ _ _ _ _ rfl rfl r rfl rfl w _ _ _ _ _ _
      (by rw [match_phase j u h i ne];exact (phase_index pos j k).mpr hk))

def twisted (c : C2Cofinite W) (pos : 0 < N) (match_phase : B.Aligned F g N) :
    TwistedModule g N (RowSum.Space F.row) where
  YM := B.modes F N
  vacuum_YM := B.vacuum F N pos
  truncation := B.split.truncated _ _ pos
  support := B.support F pos match_phase
  jacobi := B.jacobi F c pos match_phase
  weight := RowSum.weight (F.row)
  isInternal := RowSum.internal _
  L0_weight := by
    intro α x h
    have e := (RowSum.eigen _ α x).mp h
    funext i
    rw [← B.stress,← one_mul (N:ℤ),B.ordinary F N pos]
    exact congrFun e i
  finrank := RowSum.finite _
  boundedBelow := RowSum.lower _

#print axioms twisted
end MonsterRoute.OppositeTensor.Phases.Axis
