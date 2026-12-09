import MirrorTestsOnly

/-! One exact exterior value per ordered triple and one exchange
coefficient per acting pair suffice. Intermediate and output labels
are parameters solely to avoid casts when exchanging the inputs. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Canonical.Subdivision Gluing
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false

namespace Edge
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    {P Q R : LWModule U} {X Y Z : LWModule V}
abbrev baseOp (e : Edge P Q R X Y Z) : Op P Q R := ⟨e.I,e.first⟩
abbrev latOp (e : Edge P Q R X Y Z) : Op X Y Z := ⟨e.J,e.second⟩
end Edge

variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V} {t : ℤ}
    (F : Table (U := U) L 0) (G : Table (U := U) L t)
    (P : Cocycle (Label n) Phase) (Q : Cocycle (ZMod (2*n)) Phase)

def swapPhase {H : Type} [AddCommGroup H] (Z : Cocycle H Phase) (x y : H) := scalar (-Z.O x y)

theorem right_split {H : Type} [AddCommGroup H] (Z : Cocycle H Phase) (x y z : H) :
    rightPhase Z x y z = swapPhase Z x y * leftPhase Z y x z := by
  rw [rightPhase,swapPhase,leftPhase,sub_eq_add_neg,scalar_add]

def Live : Prop := ∀ i j l e, (G i j l e).baseOp ≠ 0 ∧ (G i j l e).latOp ≠ 0

def ExchangeTests : Prop := ∀ i j,
  let g := F i j _ rfl
  let c := F j i _ (add_comm j i)
  SwapTest (swapPhase P (x0 i) (x0 j)) g.baseOp c.baseOp ∧
  SwapTest (swapPhase Q (y0 i) (y0 j)) g.latOp c.latOp

def ValueTests : Prop := ∀ i j k m z (e : i+j=m) (f : i+(j+k)=z) (l : m+k=z),
  let a := G i (j+k) z f
  let b := G j k _ rfl
  let h := G m k z l
  let g := F i j m e
  Test (leftPhase P (x0 i) (x0 j) (xt t k)) a.baseOp b.baseOp h.baseOp g.baseOp ∧
  Test (leftPhase Q (y0 i) (y0 j) (yt t k)) a.latOp b.latOp h.latOp g.latOp

omit [NeZero n] in
theorem row_add (t : ℤ) (i j l : ZMod n) (eq : i+j=l) :
    (((0:ℤ):ZMod n)+i,-i) + ((t:ZMod n)+j,-j) = ((t:ZMod n)+l,-l) := by
  subst l
  ext <;> simp <;> abel

omit [NeZero n] in
theorem row_forced (grid : SplitFusion (U := U) L) (i j l : ZMod n) (e : i+j=l) :
    Forced (Row (U := U) L 0 i) (Row (U := U) L 0 j) (Row (U := U) L 0 l) := by
  unfold Row block
  rw [← row_add 0 i j l e]
  exact grid_forced grid _ _

omit [NeZero n] in
theorem row_spans (lines : Products.Frame.Lines (U := U) L) (t : ℤ)
    (i j l : ZMod n) (e : i+j=l)
    (a : Op (Row (U := U) L 0 i) (Row (U := U) L t j) (Row (U := U) L t l)) (h : a ≠ 0) :
    Spans a := by
  unfold Row block at a h ⊢
  revert h a
  rw [← row_add t i j l e]
  exact grid_spans lines _ _

theorem agreements (su : StronglyRational U.V) (grid : SplitFusion (U := U) L)
    (lines : Products.Frame.Lines (U := U) L)
    (live : Live F) (live' : Live G) (swap : ExchangeTests F P Q) (values : ValueTests F G P Q) :
    Agreements F G P Q := by
  intro i j k
  have a := values i j k _ _ rfl rfl (add_assoc i j k)
  have b := values j i k _ _ (add_comm j i) (interchange i j k) (add_assoc i j k)
  have g := live i j _ rfl
  have c := live j i _ (add_comm j i)
  have h := live' (i+j) k _ (add_assoc i j k)
  dsimp only
  rw [right_split,right_split]
  constructor
  · exact tests_suffice su (grid.simple _) (grid.simple _) (grid.simple _) (grid.simple _)
      (grid.simple _) (grid.simple _)
      (G i (j+k) _ rfl).baseOp (G j k _ rfl).baseOp
      (G j (i+k) _ (interchange i j k)).baseOp (G i k _ rfl).baseOp
      (G (i+j) k _ (add_assoc i j k)).baseOp (F i j _ rfl).baseOp
      (F j i _ (add_comm j i)).baseOp
      (row_forced grid i j _ rfl) (row_forced grid j i _ (add_comm j i))
      (row_spans lines t _ _ _ (add_assoc i j k) _ h.1)
      (row_spans lines 0 _ _ _ rfl _ g.1)
      (row_spans lines 0 _ _ _ (add_comm j i) _ c.1)
      _ _ _ a.1 b.1 (swap i j).1
  · exact tests_suffice (VOA.Classification.COne.V2m_stronglyRational n (NeZero.pos n))
      (lattice_simple _ _) (lattice_simple _ _) (lattice_simple _ _) (lattice_simple _ _)
      (lattice_simple _ _) (lattice_simple _ _)
      (G i (j+k) _ rfl).latOp (G j k _ rfl).latOp
      (G j (i+k) _ (interchange i j k)).latOp (G i k _ rfl).latOp
      (G (i+j) k _ (add_assoc i j k)).latOp (F i j _ rfl).latOp
      (F j i _ (add_comm j i)).latOp
      (lattice_forced _ g.2) (lattice_forced _ c.2)
      (lattice_spans _ h.2) (lattice_spans _ g.2) (lattice_spans _ c.2)
      _ _ _ a.2 b.2 (swap i j).2

#print axioms agreements
end MonsterRoute.Reflection.Single.Series
end
