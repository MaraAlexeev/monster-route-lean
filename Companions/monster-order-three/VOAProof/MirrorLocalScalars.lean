import MirrorUniqueScalars
import MirrorFiniteTests

/-! Every position of both tables has its own uniquely determined
exchange or association scalar. All that must agree across positions
is the choice of normalized arrows and a single abelian cocycle per
theory whose specified entries are precisely these scalars. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Canonical.Subdivision Gluing
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false

def Determined (p : ℂ → Prop) := ∃ a : ℂ, a ≠ 0 ∧ p a ∧ ∀ b, p b → b = a

variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V} {t : ℤ}
    (F : Table (U := U) L 0) (G : Table (U := U) L t)
    (grid : SplitFusion (U := U) L) (dim : Dimensions (U := U) L)

include dim in
theorem every_exchange (live : Live F) (i j : ZMod n) :
    let g := F i j _ rfl
    let c := F j i _ (add_comm j i)
    Determined (fun d => SwapTest d g.baseOp c.baseOp) ∧
    Determined (fun d => SwapTest d g.latOp c.latOp) := by
  have g := live i j _ rfl
  have c := live j i _ (add_comm j i)
  exact ⟨unique_exchange _ _ g.1 c.1
    (row_spans (lines_of_dimensions dim) 0 _ _ _ (add_comm j i) _ c.1),
    unique_exchange _ _ g.2 c.2 (lattice_spans _ c.2)⟩

include dim grid in
theorem every_association (su : StronglyRational U.V) (live : Live F) (live' : Live G)
    (i j k m z : ZMod n) (e : i+j=m) (f : i+(j+k)=z) (l : m+k=z) :
    let a := G i (j+k) z f
    let b := G j k _ rfl
    let h := G m k z l
    let g := F i j m e
    Determined (fun d => Test d a.baseOp b.baseOp h.baseOp g.baseOp) ∧
    Determined (fun d => Test d a.latOp b.latOp h.latOp g.latOp) := by
  have a := live' i (j+k) z f
  have b := live' j k _ rfl
  have h := live' m k z l
  have g := live i j m e
  have lines := lines_of_dimensions dim
  constructor
  · exact unique_association su (grid.simple _) (grid.simple _) (grid.simple _) (grid.simple _)
      (grid.simple _) (G i (j+k) z f).baseOp (G j k _ rfl).baseOp
      (G m k z l).baseOp (F i j m e).baseOp a.1 b.1 (row_forced grid i j m e)
      (row_spans lines t m k z l _ h.1) (row_spans lines 0 i j m e _ g.1)
  exact unique_association (VOA.Classification.COne.V2m_stronglyRational n (NeZero.pos n))
    (lattice_simple _ _) (lattice_simple _ _) (lattice_simple _ _) (lattice_simple _ _)
    (lattice_simple _ _) (G i (j+k) z f).latOp (G j k _ rfl).latOp
    (G m k z l).latOp (F i j m e).latOp a.2 b.2 (lattice_forced _ g.2)
    (lattice_spans _ h.2) (lattice_spans _ g.2)

#print axioms every_exchange
#print axioms every_association
end MonsterRoute.Reflection.Single.Series
end
