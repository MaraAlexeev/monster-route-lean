import RowGround
import CurrentSquare
import MixedFields

/-! Build the actual adjacent operator on the placed simple rows.
The two old axes determine all the ordinary products. Weight and
skew symmetry remove the self-product obstruction. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Module Seeds
universe u v w
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : Module.End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {N : ℕ} [NeZero N] {D : Rows C N} {E : Old C W}
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [Balanced V]
    {G : Type w} [AddCommGroup G]
    (P : Phases V G) (p : P.Onto) (R : Realization W V)
    (d : ZMod N → G) (step : ∀ i, d 1 + d i = d (i+1))
    (e : ∀ i, Seeds.Embedding D E i (P.row p R (d i)))

def placed (i : ZMod N) : Model D E i :=
  (e i).model (R.simple _ (P.invertible p (d i)))

def arrow (i : ZMod N) := P.field p R (d 1) (d i) (d (i+1)) (step i)

theorem no_square (c : C2Cofinite W) (two : (1+1 : ZMod N) ≠ 0)
    (x : (P.row p R (d 1)).carrier) (h : x ∈ (P.row p R (d 1)).isMod.weight 1) :
    Model.Commutes (P.placed p R d e) (P.arrow p R d step) ((e 1).j x) := by
  intro i y
  let M := P.placed p R d e
  let I := P.arrow p R d step 1
  have high : ∀ n : ℕ, 0 < n → I.val n x x = 0 :=
    Model.high (M (1+1)) (M 1) two h I
  have q : d (1+1) + d i = d (i+1+1) := by
    rw [← step (i+1),← step i,← step 1,add_assoc]
  have t := P.jacobi p R c (d 1) (d 1) (d i) (d (1+1)) (d (i+1)) (d (i+1+1))
    (d (i+1)) (step 1) (step i) q (step (i+1)) (step i) (step (i+1)) x x y 1 (-1) 0
  have r := Channels.Arrow.commute
    (P.exchange p R _ _ _ (step 1) (step 1)).skew high t
  push_cast at r
  change (P.arrow p R d step (i+1)).val 1 ((e 1).q ((e 1).j x))
      ((P.arrow p R d step i).val (-1) ((e 1).q ((e 1).j x)) y) =
    (P.arrow p R d step (i+1)).val (-1) ((e 1).q ((e 1).j x))
      ((P.arrow p R d step i).val 1 ((e 1).q ((e 1).j x)) y)
  rw [(e 1).left]
  exact r

def adjacent (c : C2Cofinite W) (two : (1+1 : ZMod N) ≠ 0)
    (old : ∀ a ∈ U, ∃ u, E.M.YM u = a)
    (x : (P.row p R (d 1)).carrier) (h : x ∈ (P.row p R (d 1)).isMod.weight 1)
    (ne : x ≠ 0) : Adjacent D := by
  let M := P.placed p R d e
  have one : (1 : ZMod N) ≠ 0 := fun t => two (by rw [t,zero_add])
  refine Model.adjacent M (P.arrow p R d step) ((M 1).ground one h ne)
    ((M 1).inside x) old (fun i => P.field_ne p R _ _ _ (step i)) ?_
    (P.no_square p R d step e c two x h)
  intro i n out u v
  refine P.on_int p R _ _ _ (step i) 0 n ?_ u v
  rintro ⟨k,rfl⟩
  exact out ⟨-k-1,by push_cast;ring⟩

#print axioms no_square
#print axioms adjacent
end MonsterRoute.OppositeTensor.Phases
