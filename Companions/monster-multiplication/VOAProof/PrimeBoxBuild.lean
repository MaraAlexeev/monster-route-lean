import PrimeBoxGrading
import Extension

/-! The only coherence input used on an isotropic subgroup is the
two-order projective exchange law for its ordinary arrows. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Boxes
open VOA VOA.VertexOperatorAlgebra Module Gluing RowSum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [AddCommGroup G] [Fintype G] {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {L : G → LWModule V}

namespace Normalized
variable (A : Normalized L) {P : Cocycle G Phase}

def Exchange (P : Cocycle G Phase) : Prop :=
  ∀ i j u v, ∃ N : ℕ, ∀ k w, mulBySubPow N
    (defect A.Y (scalar (exchange P i j k)) (put L i u) (put L j v) (put L k w)) = 0

def fields (e : A.Exchange P) : Fields G (Space L) where
  P := P
  proj := proj L
  total := total L
  idem i x := proj_same i _
  off i j ne x := proj_off j i ne _
  Y := A.Y
  shifts := by
    intro i j x y hx hy p
    rw [← hx,← hy]
    change proj L (i+j) (A.pair (-p-1) (put L i (x i)) (put L j (y j))) =
      A.pair (-p-1) (put L i (x i)) (put L j (y j))
    rw [A.single _ i j _ rfl]
    exact proj_same (L:=L) (i+j) _
  braided := by
    intro i j x y hx hy
    obtain ⟨N,h⟩ := e i j (x i) (y j)
    refine ⟨N,fun k z hz => ?_⟩
    rw [← hx,← hy,← hz]
    exact h k (z k)

def conformal (s : Spectrum L) (e : A.Exchange P) : Conformal (A.fields e) where
  grading := grade L
  internal := s.internal
  finite _ := finite L _
  positive d neg := by
    apply bot_unique
    intro x h
    obtain ⟨u,m,rfl⟩ := A.low s neg.le h
    rw [V.positivity d neg,Submodule.mem_bot] at m
    rw [m,map_zero]
    exact zero_mem _
  project i d x h := put_weight L i (h i)
  weight := A.shift
  vac := A.base V.vacuum
  vac_mem := put_weight L 0 ((A.unit_grade 0 _).mpr V.vacuum_mem)
  vac_zero := proj_same _ _
  vac_grade := by
    apply le_antisymm
    · intro x h
      obtain ⟨u,m,rfl⟩ := A.low s le_rfl h
      rw [V.vacuum_grade] at m
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp m
      exact Submodule.mem_span_singleton.mpr ⟨a,(map_smul _ _ _).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (put_weight L 0 ((A.unit_grade 0 _).mpr V.vacuum_mem))
  unit := (A.field_neutral _).trans (weak L).vacuum_YM
  create := A.creation
  ω := A.base V.conformalVector
  stress_mem := put_weight L 0 ((A.unit_grade 2 _).mpr V.conformal_mem)
  stress_zero := proj_same _ _
  charge := V.centralCharge
  vir := by
    intro m k
    simp only [fields,A.field_neutral]
    exact Moonshine.VnatAxioms.module_virasoro (weak L) m k
  energy := by
    intro d x hx
    change mode (A.Y _) 1 x = _
    rw [A.field_neutral]
    exact (eigen L d x).mp hx
  translate := A.derivative

def build (s : Spectrum L) (e : A.Exchange P) (c : P.Solution) : VertexOperatorAlgebra (Space L) :=
  (A.conformal s e).build c

theorem diagonal (s : Spectrum L) (e : A.Exchange P) (c : P.Solution) (u : B) :
    (A.build s e c).Y (A.base u) = (weak L).YM u :=
  ((A.fields e).neutral c _ (proj_same 0 _)).trans (A.field_neutral u)

#print axioms build
end Normalized
end MonsterRoute.Canonical.Subdivision.Boxes
