import OrdinaryNormalization
import MirrorFiniteTests

/-! Normalize ordinary arrows on a list and its translate, before
constructing either tensor product. The same argument works for base
labels and for lattice representatives with carries. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Channels
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {n : ℕ} [NeZero n]

private def move {P Q : LWModule V} (e : P=Q) (x : P.carrier) : Q.carrier := e ▸ x

structure ListChoice (M : ℤ → ZMod n → LWModule V) where
  unit : A ≃ₗ[ℂ] (M 0 0).carrier
  op : ∀ (t : ℤ) (i j l : ZMod n), i+j=l → Op (M 0 i) (M t j) (M t l)
  live : ∀ t i j l e, op t i j l e ≠ 0
  left : ∀ t j, LeftAt (P := M 0 0) (Q := M t j) unit (op t 0 j j (zero_add j))
  right : ∀ i, RightAt (P := M 0 0) (Q := M 0 i) unit (op 0 i 0 i (add_zero i))

private def conditions (M : ℤ → ZMod n → LWModule V) (u : A ≃ₗ[ℂ] (M 0 0).carrier)
    (t : ℤ) (i j l : ZMod n) (I : Op (M 0 i) (M t j) (M t l)) : Prop :=
  (∀ a : i=0, ∀ b : l=j, ∀ (k : ℤ) x y,
    I.1 k (move (congrArg (M 0) a.symm) (u x)) y =
      move (congrArg (M t) b.symm) (mode ((M t j).isMod.YM x) k y)) ∧
  (∀ a : t=0, ∀ b : j=0, ∀ c : l=i, ∀ x,
    let v := move (congrArg₂ M a.symm b.symm) (u V.vacuum)
    I.1 (-1) x v = move (congrArg₂ M a.symm c.symm) x ∧
      ∀ k : ℤ, 0 ≤ k → I.1 k x v = 0)

omit [NeZero n] in
theorem choose_list (M : ℤ → ZMod n → LWModule V) (u : A ≃ₗ[ℂ] (M 0 0).carrier)
    (act : ∀ x k y, u (V.smul x k y) = mode ((M 0 0).isMod.YM x) k (u y))
    (arrows : ∀ (t : ℤ) (i j l : ZMod n), i+j=l → ∃ I : Op (M 0 i) (M t j) (M t l), I ≠ 0) :
    Nonempty (ListChoice M) := by
  have one (t : ℤ) (i j l : ZMod n) (eq : i+j=l) :
      ∃ I : Op (M 0 i) (M t j) (M t l), I ≠ 0 ∧ conditions M u t i j l I := by
    by_cases a : i=0
    · subst i
      rw [zero_add] at eq
      subst l
      obtain ⟨I,h⟩ := left_exists u act (M t j)
      refine ⟨I,left_live u h,fun _ _ => h,?_⟩
      intro z b _
      subst t j
      exact both_units u act h
    by_cases b : t=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := b
      rw [add_zero] at eq
      subst l
      obtain ⟨I,h⟩ := left_exists u act (M 0 i)
      obtain ⟨J,p,q⟩ := right_exists u h
      exact ⟨J,p,fun z => (a z).elim,fun _ _ _ => q⟩
    obtain ⟨I,h⟩ := arrows t i j l eq
    exact ⟨I,h,fun z => (a z).elim,fun z w => (b ⟨z,w⟩).elim⟩
  choose I h using one
  exact ⟨⟨u,I,fun t i j l e => (h t i j l e).1,
    fun t j => (h t 0 j j (zero_add j)).2.1 rfl rfl,
    fun i => (h 0 i 0 i (add_zero i)).2.2 rfl rfl rfl⟩⟩

#print axioms choose_list
end MonsterRoute.Reflection.Single.Series
end
