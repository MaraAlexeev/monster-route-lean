import TensorChannels
import PhaseJacobi

/-! The categorical join supplies ordinary intertwining operators
over the original base. Their Jacobi identities hold on every
triple of summands, including the new mixed summands. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA
universe v u w w'
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type w} [AddCommGroup G] {H : Type w'} [AddCommGroup H]
    (A : Phases C G) (a : A.Onto) (R : Realization W C)

theorem jacobi (c : C2Cofinite W) (i j k d e f g : G)
    (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f)
    (v : i+k=g) (w : j+g=f)
    (x : (A.row a R i).carrier) (y : (A.row a R j).carrier)
    (z : (A.row a R k).carrier) (m n l : ℤ) :
    Channels.Arrow.Jacobi (A.field a R i j d p) (A.field a R d k f r)
      (A.field a R j k e q) (A.field a R i e f t)
      (A.field a R i k g v) (A.field a R j g f w) x y z m n l := by
  have s := (add_comm j i).trans p
  exact Channels.Arrow.jacobi c
    (R.simple _ (A.invertible a i)) (R.simple _ (A.invertible a j))
    (R.simple _ (A.invertible a k)) (R.simple _ (A.invertible a f))
    (A.associated a R i j k d e f p q r t) (A.associated a R j i k d g f s v r w)
    (A.exchange a R i j d p s).skew
    (A.on_int a R i e f t m) (A.on_int a R j g f w n)
    (by simpa using A.on_int a R i j d p 0) (by simpa using A.on_int a R j i d s 0) x y z l

variable (B : Phases C H) (b : B.Onto)
include a b in
theorem join_onto (h : Central A B) : (join A B h).Onto := by
  intro i j p
  let _ := join_strong A B a b h i j 0 p
  unfold eval
  constructor
  · infer_instance
  · intro X
    infer_instance

def joins (R : Realization W C) (a : A.Onto) (b : B.Onto) (h : Central A B) :=
  (join A B h).field (join_onto A a B b h) R

theorem mixed (c : C2Cofinite W) {m n : ℕ} (cop : Nat.Coprime m n)
    (u : ∀ i : G, m • i = 0) (v : ∀ j : H, n • j = 0) :
    let h := central_of_coprime A B a b cop u v
    let F := joins A B R a b h
    (∀ i j k p, F i j k p ≠ 0 ∧ Channels.Arrow.On (F i j k p) 0) ∧
    ∀ i j k d e f g p q r t s w x y z (l m' n' : ℤ),
      Channels.Arrow.Jacobi (F i j d p) (F d k f r)
        (F j k e q) (F i e f t) (F i k g s) (F j g f w) x y z m' n' l := by
  intro h F
  let U := join A B h
  have o := join_onto A a B b h
  exact ⟨fun i j k p => ⟨U.field_ne o R i j k p,by
      have t := U.on_int o R i j k p 0
      rw [Int.cast_zero] at t
      exact t⟩,
    fun i j k d e f g p q r t s w x y z l m' n' =>
      U.jacobi o R c i j k d e f g p q r t s w x y z m' n' l⟩

#print axioms jacobi
#print axioms mixed
end MonsterRoute.OppositeTensor.Phases
