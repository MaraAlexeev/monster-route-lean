import CubeInversion
import LayerDecomposition
import SourceTrace
import CubeGrades

/-! Read the source and mixed cube identities from finite grades. -/
noncomputable section
namespace MonsterRoute.Three
open VOA MonsterRoute.Torsion
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {p : ℕ} [Fact p.Prime] {L : Plane p → LWModule U}

def layer (L : Plane p → LWModule U) (v : Test U) (a j : ZMod p) :=
  single (L (a,j)).isMod (L (a,j)).h v.v

theorem layer_sum (fin : C2Cofinite U) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (v : Test U) (a j : ZMod p) (z : UpperHalfPlane) :
    (layer L v a j).terms.Sums z (actual simple v z a j) := by
  rw [actual,columnAt,traceBlock_coe]
  exact single_sum fin _ (lowest simple (a,j)) v.v z

def cubeLayers (L : Plane p → LWModule U) (u v w : Test U) (x : Triple p) :=
  ((layer L u x.1 x.2.1).product (layer L v x.1 x.2.2)).product
    (layer L w (-(x.2.1+x.2.2)) x.1)

def CubeGrades (L : Plane p → LWModule U) : Prop :=
  ∀ u v w, Nonempty (Decomposition (cubeLayers L u v w) (u.k+v.k+w.k))

variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
    {e : Inclusion U V}

theorem cube_traces (src : SourceSum e (fun j => L (0,j))) (srV : StronglyRational V)
    (holV : Holomorphic V) (fin : C2Cofinite U) (s : Spectrum L)
    (simple : ∀ x, (L x).isMod.IsIrreducible) (g : CubeGrades L) :
    Cube Test.k (actual simple) := by
  refine ⟨source_realized src srV holV fin s simple,?_⟩
  intro u v w
  obtain ⟨d⟩ := g u v w
  have r := layer_sum fin simple
  have h := d.realized
    (fun x z => actual simple u z x.1 x.2.1 * actual simple v z x.1 x.2.2 *
      actual simple w z (-(x.2.1+x.2.2)) x.1)
    (fun x z => by
      rw [cubeLayers,Layers.terms_product,Layers.terms_product]
      exact ((r u x.1 x.2.1 z).product (r v x.1 x.2.2 z)).product
        (r w (-(x.2.1+x.2.2)) x.1 z))
  simpa only [mixed,diagThree,Fintype.sum_prod_type] using! h

theorem graded_cube_S (sr : StronglyRational U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (src : SourceSum e (fun j => L (0,j))) (srV : StronglyRational V)
    (holV : Holomorphic V) (g : CubeGrades L) : NormalizedS L :=
  cube_S sr charge s simple faithful quiet
    (cube_traces src srV holV sr.c2Cofinite s simple g)

theorem graded_cube_current (sr : StronglyRational U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (src : SourceSum e (fun j => L (0,j))) (srV : StronglyRational V)
    (holV : Holomorphic V) (g : CubeGrades L) :
    (L (1,-1)).isMod.weight (1-1/(p:ℂ)) ≠ ⊥ :=
  prime_current s sr.c2Cofinite charge
    (graded_cube_S sr charge s simple faithful quiet src srV holV g) quiet

#print axioms cube_traces
#print axioms graded_cube_S
#print axioms graded_cube_current
end MonsterRoute.Three
