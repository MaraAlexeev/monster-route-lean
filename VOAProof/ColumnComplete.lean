import ColumnCells
import FullReturns

/-! On a realized column, the full ordinary tensor correspondence,
the labelled old axis and the old cell identifications suffice.
No comparisons of single returns or nonzero coefficients remain. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical OppositeTensor
open Fractional.Recovery
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    {P : Phases C (Fin n)} {p : P.Onto} {R : Realization (fixedTheory g) C}
    {L : Phases.Axis P p R W} (O : OldAxis T L)
    (X : Fin n → C) (inv : ∀ i, HasInverse (X i))

variable (E : Cells T j (fun i => R.model (X i) (inv i))) (K : T.Column j) (sv : V.IsSimple)

include O E in
private theorem zero_case (J : Channels.Arrow (P.row p R 0) (R.model (X 0) (inv 0)) (R.model (X 0) (inv 0)))
    (eq : ∀ r x y, E.output (J.val r x y) = (T.rows 0).Z.val r (L.split.put 0 x) (E.input 0 y)) :
    J = R.read (P.invertible p 0) (inv 0) (inv 0) (P.unitAt (X 0)).hom := by
  let I := R.read (P.invertible p 0) (inv 0) (inv 0) (P.unitAt (X 0)).hom
  have n : Channels.phase ((P.row p R 0).h+(R.model (X 0) (inv 0)).h-(R.model (X 0) (inv 0)).h) = 1 := by
    simpa only [add_sub_cancel_right] using
      Phases.Returns.old_integral p R 0 0 0 (zero_add _)
  apply Subtype.ext
  funext r
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change J.val r x y = I.val r x y
  by_cases h : Channels.phase r = 1
  · obtain ⟨m,rfl⟩ := (Channels.phase_integral _).mp h
    obtain ⟨u,rfl⟩ := O.onto x
    apply E.output_inj
    rw [eq,O.unit,vacuum_fixed]
    have t := E.output_act u m y
    have q : I.val m (L.base u) y = (R.model (X 0) (inv 0)).isMod.act u m y := L.left (inv 0) u m y
    rw [q]
    exact t.symm
  have no := mt (Channels.phase_eq r ((P.row p R 0).h+(R.model (X 0) (inv 0)).h-(R.model (X 0) (inv 0)).h)).mpr
    (show Channels.phase r ≠ Channels.phase ((P.row p R 0).h+(R.model (X 0) (inv 0)).h-(R.model (X 0) (inv 0)).h) by rw [n];exact h)
  rw [Channels.weight_coset J.property r no,Channels.weight_coset I.property r no]

include O E sv in
theorem Column.moving_of_cells (full : R.Full) (c : C2Cofinite (fixedTheory g)) : K.MovingPairs := by
  choose J h using E.restrict O sv
  have live (i k : Fin n) (q : i+k=0) : J i k q ≠ 0 := by
    obtain ⟨r,x,y,_,ne⟩ := E.sample O K sv i k q
    intro z
    apply ne
    rw [← h i k q,z]
    exact map_zero _
  let Y : Phases.OrdinaryReturns P p R :=
    ⟨X,inv,J,live,zero_case O X inv E _ (h 0 0 _)⟩
  let S := Y.returns full
  have same (i k : Fin n) (q : i+k=0) : S.prescribed p R (inv 0) i k q = J i k q :=
    Y.prescribed full i k q
  let Q : S.Charges p R (inv 0) :=
    { value := K.charge
      zero := by simp [Column.charge]
      add := K.charge_add
      sample := by
        intro i k q
        obtain ⟨r,x,y,t,ne⟩ := E.sample O K sv i k q
        refine ⟨r,x,y,t,fun z => ne ?_⟩
        rw [same] at z
        rw [← h i k q]
        exact (congrArg E.output z).trans (map_zero _) }
  apply K.moving_of_tensor L S Q sv c (K.aligned O) E.equiv E.weight
  intro i x v k
  rw [same]
  change E.output ((J (-i) i _).val ((k:ℂ)/n) (L.split.get (-i) v) x) =
    (T.rows i).Z.val ((k:ℂ)/n) (avg T.z n (T.a^i.val)⁻¹ v) (E.input i x)
  rw [h _ _ (neg_add_cancel i),← T.root_neg,O.project]

#print axioms Column.moving_of_cells
end MonsterRoute.PowerSectors.Desc.ReturnGrid
