import GradedCube

/-! Canonical total degrees in the mixed cube. The extension input can
be stated using just one VOA of charge 72, its square insertions and
diagonal blocks on each joint grade. -/
noncomputable section
namespace MonsterRoute.Three
open VOA MonsterRoute.Torsion
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {p : ℕ} [Fact p.Prime] {L : Plane p → LWModule U}

def bottom3 (s : Spectrum L) (x : Triple p) : ℕ :=
  (integral3 s (support3 x) (null3 x)).choose

theorem bottom3_eq (s : Spectrum L) (x : Triple p) :
    floor3 L (support3 x) = bottom3 s x :=
  (integral3 s (support3 x) (null3 x)).choose_spec

def degree3 (s : Spectrum L) (x : Triple p) := total3 (bottom3 s x)

abbrev fibre3 (s : Spectrum L) (n : ℕ) (x : Triple p) :
    Fintype ((degree3 s x) ⁻¹' {n}) :=
  (finite3 (bottom3 s x) n).fintype

theorem align3 (s : Spectrum L) (charge : U.centralCharge = 24)
    (u v w : Test U) (x : Triple p) (i : Indices3) :
    (cubeLayers L u v w x).power i = 0-(72:ℂ)/24+degree3 s x i := by
  change (L (x.1,x.2.1)).h-U.centralCharge/24+i.1.1 +
    ((L (x.1,x.2.2)).h-U.centralCharge/24+i.1.2) +
    ((L (-(x.2.1+x.2.2),x.1)).h-U.centralCharge/24+i.2) = _
  rw [charge,degree3,total3]
  push_cast
  have h := bottom3_eq s x
  change (L (x.1,x.2.1)).h+(L (x.1,x.2.2)).h+(L (-(x.2.1+x.2.2),x.1)).h =
    (bottom3 s x:ℂ) at h
  linear_combination h

structure TensorCube (s : Spectrum L) where
  E : Obj
  charge : E.V.centralCharge = 72
  sr : StronglyRational E.V
  hol : Holomorphic E.V
  insert : Test U → Test U → Test U → E.A
  wt : ∀ u v w, insert u v w ∈ sqWeightSpace E.V ((u.k+v.k+w.k:ℕ):ℂ)
  blocks : ∀ u v w n,
    letI : ∀ x, Fintype ((degree3 s x) ⁻¹' {n}) := fibre3 s n
    BlocksAt ((single (adjointModule E.V) 0 (insert u v w)).block n)
      (fun a : Σ x, ((degree3 s x) ⁻¹' {n}) => (cubeLayers L u v w a.1).block a.2.val)

theorem TensorCube.grades {s : Spectrum L} (E : TensorCube s)
    (charge : U.centralCharge = 24) : CubeGrades L := by
  intro u v w
  exact ⟨{
    E := E.E
    sr := E.sr
    hol := E.hol
    v := E.insert u v w
    wt := E.wt u v w
    degree := degree3 s
    align := fun x i => by rw [E.charge]; exact align3 s charge u v w x i
    finite := fun x n => fibre3 s n x
    piecesAt := E.blocks u v w }⟩

theorem reflecting_line {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {e : Inclusion U V}
    (sr : StronglyRational U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (src : SourceSum e (fun j => L (0,j))) (srV : StronglyRational V)
    (holV : Holomorphic V) (E : TensorCube s) :
    Module.finrank ℂ ((L (1,-1)).isMod.weight (1-1/(p:ℂ))) = 1 :=
  cube_dimension sr charge s simple faithful quiet
    (cube_traces src srV holV sr.c2Cofinite s simple (E.grades charge))

#print axioms align3
#print axioms TensorCube.grades
#print axioms reflecting_line
end MonsterRoute.Three
