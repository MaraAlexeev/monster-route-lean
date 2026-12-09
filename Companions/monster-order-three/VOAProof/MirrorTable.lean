import MirrorRead
import MirrorSix
import MirrorWeights

/-! Tables of separately supplied ordinary intertwiners. The sources
of the two insertions always lie on the first list. Their common
target module lies on the list t, with t=0 or t=1 in the application. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Channels Crossing Canonical.Subdivision Gluing VOA.Huang.MatrixCoeff
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 9000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}
    {P Q R S T M N : LWModule W}

/-- The complete scalar comparisons for one actual set of six arrows. -/
def Checks (a b : ℂ)
    (I : IntertwiningModes P.carrier T.carrier S.carrier)
    (J : IntertwiningModes Q.carrier R.carrier T.carrier)
    (K : IntertwiningModes Q.carrier M.carrier S.carrier)
    (L : IntertwiningModes P.carrier R.carrier M.carrier)
    (H : IntertwiningModes N.carrier R.carrier S.carrier)
    (G : IntertwiningModes P.carrier Q.carrier N.carrier) : Prop :=
  ∀ u ∈ vectors P, ∀ v ∈ vectors Q, ∀ x ∈ vectors R, ∀ f ∈ dual S, ∀ σ,
    Compare a b (prodCoeff I J f u v x) (prodCoeff K L f v u x)
      (iterCoeff H G f u v x) σ

variable {n : ℕ} [NeZero n] {U : Obj} (L : Label n → LWModule U.V)
abbrev Lat (n : ℕ) [NeZero n] (t : ℤ) (i : ZMod n) := lattice n (t+2*i.val)
abbrev Row (t : ℤ) := block (U := U) L t

abbrev Table (t : ℤ) := ∀ i j l : ZMod n, i+j=l →
  Edge (Row (U := U) L 0 i) (Row (U := U) L t j) (Row (U := U) L t l)
    (Lat n 0 i) (Lat n t j) (Lat n t l)

variable {L} {t : ℤ}
    (F : Table (U := U) L 0) (G : Table (U := U) L t)

def listFields : ListFields (family (U := U) L 0) (family (U := U) L t) :=
  fun i j => (G i j _ rfl).field

theorem list_output (i j l) (e : i+j=l) :
    output (listFields G) i j l e = (G i j l e).field := by
  subst l
  rfl

def leftPhase {H : Type} [AddCommGroup H] (P : Cocycle H Phase) (x y z : H) :=
  scalar (-P.F x y z)

def rightPhase {H : Type} [AddCommGroup H] (P : Cocycle H Phase) (x y z : H) :=
  scalar (-P.O x y - P.F y x z)

abbrev x0 (i : ZMod n) := (Phases.line i).1
abbrev xt (t : ℤ) (i : ZMod n) := ((labelsAt n t).point i).1
abbrev y0 (i : ZMod n) := (Phases.line i).2
abbrev yt (t : ℤ) (i : ZMod n) := ((labelsAt n t).point i).2

omit [NeZero n] in
theorem interchange (i j k : ZMod n) : j+(i+k)=i+(j+k) := by abel

def Agreements (P : Cocycle (Label n) Phase) (Q : Cocycle (ZMod (2*n)) Phase) : Prop :=
  ∀ i j k,
    let I := G i (j+k) _ rfl
    let J := G j k _ rfl
    let K := G j (i+k) _ (interchange i j k)
    let B := G i k _ rfl
    let H := G (i+j) k _ (add_assoc i j k)
    let C := F i j _ rfl
    Checks (P := Row (U := U) L 0 i) (Q := Row (U := U) L 0 j)
      (R := Row (U := U) L t k) (S := Row (U := U) L t (i+(j+k)))
      (T := Row (U := U) L t (j+k)) (M := Row (U := U) L t (i+k)) (N := Row (U := U) L 0 (i+j))
      (leftPhase P (x0 i) (x0 j) (xt t k)) (rightPhase P (x0 i) (x0 j) (xt t k))
      I.I J.I K.I B.I H.I C.I ∧
    Checks (P := Lat n 0 i) (Q := Lat n 0 j) (R := Lat n t k) (S := Lat n t (i+(j+k)))
      (T := Lat n t (j+k)) (M := Lat n t (i+k)) (N := Lat n 0 (i+j))
      (leftPhase Q (y0 i) (y0 j) (yt t k)) (rightPhase Q (y0 i) (y0 j) (yt t k))
      I.J J.J K.J B.J H.J C.J

variable {P : Cocycle (Label n) Phase} {Q : Cocycle (ZMod (2*n)) Phase}

omit [NeZero n] in
theorem left_mul (x y z : Triple n) :
    leftPhase (Phases.tensor P Q) x y z = leftPhase P x.1 y.1 z.1 * leftPhase Q x.2 y.2 z.2 := by
  unfold leftPhase
  rw [← scalar_add]
  simp [Phases.tensor,neg_add_rev,add_comm]

omit [NeZero n] in
theorem right_mul (x y z : Triple n) :
    rightPhase (Phases.tensor P Q) x y z = rightPhase P x.1 y.1 z.1 * rightPhase Q x.2 y.2 z.2 := by
  unfold rightPhase
  rw [← scalar_add]
  congr 1
  simp only [Phases.tensor]
  abel

end MonsterRoute.Reflection.Single.Series
end
