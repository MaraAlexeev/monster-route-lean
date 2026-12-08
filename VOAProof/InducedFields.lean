import TensorChannels
import TensorInduce
import TurnEigen
import PhaseJacobi

/-! The induced action on all translates. No mixed fields are
supplied. The scalar convention is fixed by the two exchanges. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
open VOA Channels
universe v u w
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

structure Scalars (R : Realization W C) where
  value : End (𝟙_ C) →* ℂ
  scales : ∀ {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P)
      (m : A ⊗ B ⟶ P) (s : End (𝟙_ C)) n u v,
      (R.read a b p (act s _ ≫ m)).val n u v = value s • (R.read a b p m).val n u v

theorem Scalars.support {R : Realization W C} (S : Scalars R)
    {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P)
    (m : A ⊗ B ⟶ P) {s : End (𝟙_ C)} (e : loop A B = act s _)
    (n : ℂ) (ne : phase n ≠ S.value s) (u v) : (R.read a b p m).val n u v = 0 := by
  have h := R.exchange a b p m
  have g := R.exchange b a p ((β_ B A).hom ≫ m)
  rw [← Category.assoc,show (β_ A B).hom ≫ (β_ B A).hom = act s _ from e] at g
  exact eigen_support h g (S.scales a b p m s) n ne u v

namespace Phases
variable [Balanced C] {G : Type w} [AddCommGroup G]
    (A : Phases C G) (a : A.Onto) (R : Realization W C) (S : Scalars R)
    {X Y : C} (inv : X ⊗ Y ≅ 𝟙_ C)

include a inv in
theorem inverse_at (i : G) : HasInverse (A.obj i ⊗ X) :=
  ⟨_,⟨inverseProduct (A.inverse a i) inv⟩⟩

def orbitRow (i : G) := R.model (A.obj i ⊗ X) (A.inverse_at a inv i)

def action (i j k : G) (p : i+j=k) :
    Channels.Arrow (A.row a R i) (A.orbitRow a R inv j) (A.orbitRow a R inv k) :=
  R.read (A.invertible a i) (A.inverse_at a inv j) (A.inverse_at a inv k) (A.induced X i j k p)

def character (i : G) := S.value (A.monodromy X a inv i)

theorem character_add (i j : G) :
    A.character a R S inv (i+j) = A.character a R S inv i * A.character a R S inv j := by
  unfold character
  rw [A.monodromy_add,map_mul,mul_comm]

theorem character_pow (i : G) {n : ℕ} (e : n • i = 0) :
    (A.character a R S inv i)^n = 1 := by
  rw [character,← map_pow,A.monodromy_pow X a inv i e,map_one]

theorem action_ne (i j k : G) (p : i+j=k) : A.action a R inv i j k p ≠ 0 :=
  R.live (A.invertible a i) (A.inverse_at a inv j) (A.inverse_at a inv k) _ (A.induced_iso X a i j k p)

theorem action_zero (i j k : G) (p : i+j=k) (n : ℂ) (ne : phase n ≠ A.character a R S inv i)
    (u v) : (A.action a R inv i j k p).val n u v = 0 :=
  S.support (A.invertible a i) (A.inverse_at a inv j) (A.inverse_at a inv k) _
    (A.loop_induced X a i j (A.monodromy_spec X a inv i)) n ne u v

theorem action_on (i j k : G) (p : i+j=k) {q : ℂ} (e : phase q = A.character a R S inv i) :
    Channels.Arrow.On (A.action a R inv i j k p) q := by
  intro n ne
  exact A.action_zero a R S inv i j k p n (by rw [← e];exact mt (phase_eq ..).mp ne)

theorem action_assoc (i j k d e f : G) (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f) :
    Channels.Arrow.Associates (A.field a R i j d p) (A.action a R inv d k f r)
      (A.action a R inv j k e q) (A.action a R inv i e f t) :=
  R.associate (A.invertible a i) (A.invertible a j)
    (A.inverse_at a inv k) (A.inverse_at a inv f) (A.invertible a d) (A.inverse_at a inv e)
    _ _ _ _ (A.induced_assoc X i j k d e f p q r t)

/-- A categorical action with chosen model objects. Only support,
the unit and categorical associativity enter the analytic comparison. -/
structure Orbit (A : Phases C G) (a : A.Onto) (R : Realization W C) where
  obj : G → C
  unitLike : ∀ i, HasInverse (obj i)
  move : ∀ i j k, i+j=k → (A.obj i ⊗ obj j ≅ obj k)
  left : ∀ i, (A.one.hom ▷ obj i) ≫ (move 0 i i (zero_add _)).hom = (λ_ _).hom
  assoc : ∀ i j k d e f (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f),
    (A.mul i j d p ▷ obj k) ≫ (move d k f r).hom =
      (α_ _ _ _).hom ≫ (A.obj i ◁ (move j k e q).hom) ≫ (move i e f t).hom
  char : G → ℂ
  first : char 0 = 1
  add : ∀ i j, char (i+j) = char i * char j
  off : ∀ i j k p n, phase n ≠ char i → ∀ u v,
    (R.read (A.invertible a i) (unitLike j) (unitLike k) (move i j k p).hom).val n u v = 0

namespace Orbit
variable {A a R} (F : Orbit A a R)

def row (i : G) := R.model (F.obj i) (F.unitLike i)
def op (i j k : G) (p : i+j=k) : Channels.Arrow (A.row a R i) (F.row j) (F.row k) :=
  R.read (A.invertible a i) (F.unitLike j) (F.unitLike k) (F.move i j k p).hom

theorem op_ne (i j k : G) (p : i+j=k) : F.op i j k p ≠ 0 :=
  R.live (A.invertible a i) (F.unitLike j) (F.unitLike k) _ (by infer_instance)

theorem op_zero (i j k : G) (p : i+j=k) (n : ℂ) (ne : phase n ≠ F.char i)
    (u v) : (F.op i j k p).val n u v = 0 := F.off i j k p n ne u v

theorem op_on (i j k : G) (p : i+j=k) {q : ℂ} (e : phase q = F.char i) :
    Channels.Arrow.On (F.op i j k p) q := by
  intro n ne
  exact F.op_zero i j k p n (by rw [← e];exact mt (phase_eq ..).mp ne)

theorem op_assoc (i j k d e f : G) (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f) :
    Channels.Arrow.Associates (A.field a R i j d p) (F.op d k f r)
      (F.op j k e q) (F.op i e f t) :=
  R.associate (A.invertible a i) (A.invertible a j)
    (F.unitLike k) (F.unitLike f) (A.invertible a d) (F.unitLike e)
    _ _ _ _ (F.assoc i j k d e f p q r t)

theorem jacobi (c : C2Cofinite W) (i j k d e f g : G)
    (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f)
    (v : i+k=g) (w : j+g=f)
    (x : (A.row a R i).carrier) (y : (A.row a R j).carrier)
    (z : (F.row k).carrier)
    (m n : ℂ) (l : ℤ) (hm : phase m = F.char i) :
    Channels.Arrow.Jacobi (A.field a R i j d p) (F.op d k f r)
      (F.op j k e q) (F.op i e f t)
      (F.op i k g v) (F.op j g f w) x y z m n l := by
  by_cases hn : phase n = F.char j
  · have s := (add_comm j i).trans p
    exact Channels.Arrow.jacobi c
      (R.simple _ (A.invertible a i)) (R.simple _ (A.invertible a j))
      (R.simple _ (F.unitLike k)) (R.simple _ (F.unitLike f))
      (F.op_assoc i j k d e f p q r t) (F.op_assoc j i k d g f s v r w)
      (A.exchange a R i j d p s).skew
      (F.op_on i e f t hm) (F.op_on j g f w hn)
      (by simpa using A.on_int a R i j d p 0) (by simpa using A.on_int a R j i d s 0) x y z l
  have hd : phase (m+n) ≠ F.char d := by
    rw [← p,F.add,phase_add,← hm]
    exact fun eq => hn (mul_left_cancel₀ (Complex.exp_ne_zero _) eq)
  unfold Channels.Arrow.Jacobi
  rw [finsum_eq_zero_of_forall_eq_zero (fun u => by
        have h : phase (n+u) = phase n := (phase_eq ..).mpr ⟨-u-1,by push_cast;ring⟩
        rw [Channels.Arrow.front,F.op_zero j k e q _ (h.symm ▸ hn),map_zero,smul_zero]),
      finsum_eq_zero_of_forall_eq_zero (fun u => by
        have h : phase (n+l-u) = phase n := (phase_eq ..).mpr ⟨u-l-1,by push_cast;ring⟩
        rw [Channels.Arrow.front,F.op_zero j g f w _ (h.symm ▸ hn),smul_zero]),
      finsum_eq_zero_of_forall_eq_zero (fun u => by
        have h : phase (m+n-u) = phase (m+n) := (phase_eq ..).mpr ⟨(u:ℤ)-1,by push_cast;ring⟩
        rw [Channels.Arrow.rear,F.op_zero d k f r _ (h.symm ▸ hd),smul_zero]),
      smul_zero,sub_self]

#print axioms jacobi
end Orbit

def inducedOrbit : Orbit A a R where
  obj := fun i => A.obj i ⊗ X
  unitLike := A.inverse_at a inv
  move := fun i j k p => @asIso _ _ _ _ _ (A.induced_iso X a i j k p)
  left := A.induced_unit X
  assoc := A.induced_assoc X
  char := A.character a R S inv
  first := by simpa using A.character_pow a R S inv 0 (n:=1) (by simp)
  add := A.character_add a R S inv
  off := A.action_zero a R S inv

theorem action_jacobi (c : C2Cofinite W) (i j k d e f g : G)
    (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f)
    (v : i+k=g) (w : j+g=f)
    (x : (A.row a R i).carrier) (y : (A.row a R j).carrier)
    (z : (A.orbitRow a R inv k).carrier)
    (m n : ℂ) (l : ℤ) (hm : phase m = A.character a R S inv i) :
    Channels.Arrow.Jacobi (A.field a R i j d p) (A.action a R inv d k f r)
      (A.action a R inv j k e q) (A.action a R inv i e f t)
      (A.action a R inv i k g v) (A.action a R inv j g f w) x y z m n l :=
  (A.inducedOrbit a R S inv).jacobi c i j k d e f g p q r t v w x y z m n l hm

#print axioms action_ne
#print axioms character_pow
#print axioms action_jacobi
end Phases
end MonsterRoute.OppositeTensor
