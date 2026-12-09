import GoalFromActions
import MirrorCoherent
import MirrorSubgroup

/-! Adapt the subdivision project's SignAdapter and the reflection
project's skew test to the common family. After the diagonal identity
is known, the box of divisor one supplies the second axis for reflection. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Channels Canonical.Subdivision Gluing
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18000
set_option backward.isDefEq.respectTransparency false

private theorem swap_from_test {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {G : Type} [AddCommGroup G] {M : G → LWModule V} {D : OrdinaryArrows M}
    {P : Cocycle G Gluing.Phase} (p : PointedTests D P) (i j t : G) (a : i+j=t) (b : j+i=t) :
    SwapTest (swapPhase P i j) (D.op i j t a) (D.op j i t b) := by
  have w : ∃ m v u, (D.op j i t b).1 m v u ≠ 0 := by
    by_contra! z
    exact D.live j i t b (Subtype.ext (funext fun m =>
      LinearMap.ext fun v => LinearMap.ext fun u => z m v u))
  obtain ⟨m,v,u,z⟩ := w
  refine ⟨m,v,u,z,?_⟩
  rw [p.skew i j t a b]
  rfl

variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    {D : OrdinaryArrows L} {P : Cocycle (Label n) Phase}

omit [NeZero n] in
theorem sign_tests (dim : Dimensions (U:=U) L) (p : PointedTests D P) :
    SkewTests U L P := by
  have lines := lines_of_dimensions dim
  have spans (x y z) (h : x+y=z) : Spans (D.op x y z h) := by
    subst z
    exact grid_spans lines x y _ (D.live _ _ _ _)
  constructor
  · intro x y r
    have e := mutual_sign _ _ (spans x y _ rfl) (spans y x _ (add_comm y x))
      (swap_from_test p x y _ rfl (add_comm y x))
      (swap_from_test p y x _ (add_comm y x) rfl) r
    rw [mul_zero,Complex.exp_zero] at e
    exact e
  · intro x I live u k nz last Y v m hi
    exact (self_sign I _ (grid_spans lines x x I live)
      (swap_from_test p x x _ rfl rfl) (spans x x _ rfl)
      u (k:ℂ) nz last).trans (ordinary_sign _ _ m hi)

def normalize_for_box (D : OrdinaryArrows L) : Boxes.Normalized L :=
  ⟨D.unit,D.act,D.op,fun i => D.live (-i) i 0 (neg_add_cancel i),D.left,D.create⟩

def comparisons {E : Canonical.Subdivision.Data} (b : BeforeExtension U L) (su : StronglyRational U.V)
    (dim : Dimensions (U:=U) L) (p : PointedTests D P)
    (extra : (∀ x, x.1*x.2 = 0 → P.O x x = 0) → E n U L) :
    Comparisons E n U L where
  T := normalize_for_box (U:=U) D
  P := P
  tests := sign_tests (U:=U) dim p
  exchange d hd _ := by
    let S := H n d
    let M := Boxes.onBox (U:=U) L d
    let T := Boxes.restrict (U:=U) (normalize_for_box (U:=U) D) d
    have s := Boxes.spectrum b.toBeforeFusion hd
    exact sector_exchange (restrictTable S D) (restrictPhase S P) su
      s.simple (restrict_tests S p) (fun i j k _ => s.offset i j k)
      (RowSum.put M) (RowSum.get M) (RowSum.same M) T.Y T.action T.truncated
  extra := extra

end MonsterRoute.Reflection.Single.Series

namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Module Channels
open MonsterRoute.Reflection.Single.Series
open scoped Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 18000
set_option backward.isDefEq.respectTransparency false

def SeriesInputs : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V),
    StronglyRational U.V → (∃ X : Obj, Good X ∧ Nonempty (Copy U X L (H n n))) →
    SplitFusion (U := U) L → Dimensions (U := U) L → Residues (U := U) L →
    (∃ D : OrdinaryArrows L, ∃ P, PointedTests D P) ∧ Coherent (U := U) L

theorem comparisons_of_series (s : SeriesInputs) (h : FusionInputs) : ComparisonInputs := by
  intro X g n _ _ adm _ rat L _ b
  let U := pack (fixedTheory g)
  have su := b.strong rat
  let a : Fusion.ArrayData L := ⟨b.ordinary.simple,b.ordinary.full,b.ordinary.faithful⟩
  have dim : Dimensions (U := U) L :=
    Fusion.dimension_one (h U (Label n)).huang a su
      (fun x w live le => (b.positive x w live le).1) b.fusion
  have grid : SplitFusion (U := U) L := by
    refine ⟨b.ordinary.simple,b.ordinary.full,b.ordinary.faithful,?_,b.fusion⟩
    intro i j
    let B := ↥(intertwiningSpace (L i).isMod (L j).isMod (L (i+j)).isMod)
    have one : finrank ℂ B = 1 := dim i j
    have nt : Nontrivial B := Module.nontrivial_of_finrank_pos
      (show 0 < finrank ℂ B by rw [one]; decide)
    exact exists_ne (0 : B)
  have r : Residues (U := U) L := fun x => b.ordinary.residue x _ (L x).realized
  obtain ⟨⟨D,P,p⟩,coh⟩ := s n U L su b.source grid dim r
  -- Separate the sign and exchange data from the later use of the diagonal.
  let c := comparisons (E := fun _ _ _ _ => True) b su dim p (fun _ => trivial)
  refine ⟨⟨c.T,c.P,c.tests,c.exchange,fun diag => ⟨rat,fun _ _ => ?_⟩⟩⟩
  -- The coset only needs existence of a second copy over this very base.
  have boxes := Boxes.divisors b.toBeforeFusion (Boxes.from_grid c.T c.P diag c.exchange)
  obtain ⟨Y,sy,⟨pres⟩⟩ := boxes.box 1 (one_dvd n) (ne_of_lt adm.1)
  obtain ⟨Z,hz,⟨src⟩⟩ := b.source
  let dst := pres.box src b.finite.vacuum_ne_zero b.ordinary.simple b.ordinary.dis b.fusion
  exact coh.one_coset src dst hz.2.1.simple sy r dim su grid b.ordinary.positive

#print axioms MonsterRoute.Reflection.Single.Series.sign_tests
#print axioms comparisons_of_series
end MonsterRoute.Canonical.Subdivision
end
