import ReadAdd
import PairTranslation

/-! A degree-preserving version of the ordered test. Its lower bound
depends on just two of the four external weights. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

def PairMatch (F : InvariantForm V) (j : ℕ) (y w : B) (u v : A) (a t c d : ℤ) : Prop :=
  ∀ l p K : ℤ, (K+j)%n = 0 → (a+c)*(n:ℤ) ≤ K → p = a+t+c-d-2-l →
    orderedRead Z O F y w u v l p ((K:ℂ)/n) =
      fusedRead (W := W) R F y w u v l p ((K:ℂ)/n)

variable {Z O R} {j : ℕ} {y w : B} {u v : A} {a t c d : ℤ}

theorem PairMatch.add_y {x : B} (h : PairMatch Z O R F j y w u v a t c d)
    (q : PairMatch Z O R F j x w u v a t c d) :
    PairMatch Z O R F j (y+x) w u v a t c d := by
  intro l p K ok high wt
  rw [ordered_add_y,fused_add_y,h l p K ok high wt,q l p K ok high wt]

theorem PairMatch.add_w {x : B} (h : PairMatch Z O R F j y w u v a t c d)
    (q : PairMatch Z O R F j y x u v a t c d) :
    PairMatch Z O R F j y (w+x) u v a t c d := by
  intro l p K ok high wt
  rw [ordered_add_w,fused_add_w,h l p K ok high wt,q l p K ok high wt]

theorem PairMatch.add_u {x : A} (h : PairMatch Z O R F j y w u v a t c d)
    (q : PairMatch Z O R F j y w x v a t c d) :
    PairMatch Z O R F j y w (u+x) v a t c d := by
  intro l p K ok high wt
  rw [ordered_add_u,fused_add_u,h l p K ok high wt,q l p K ok high wt]

theorem PairMatch.add_v {x : A} (h : PairMatch Z O R F j y w u v a t c d)
    (q : PairMatch Z O R F j y w u x a t c d) :
    PairMatch Z O R F j y w u (v+x) a t c d := by
  intro l p K ok high wt
  rw [ordered_add_v,fused_add_v,h l p K ok high wt,q l p K ok high wt]

theorem PairMatch.dy (h : PairMatch Z O R F j y w u v (a-1) t c d) :
    PairMatch Z O R F j (W.L (-1) y) w u v a t c d := by
  intro l p K ok high wt
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have ratio : ((K-n:ℤ):ℂ)/n = (K:ℂ)/n-1 := by
    push_cast
    rw [sub_div,div_self nn]
  have r : (K-n+j)%n = 0 := by
    rw [show K-(n:ℤ)+j = K+j-n by ring,Int.sub_emod,Int.emod_self,sub_zero,ok,Int.zero_emod]
  rw [ordered_y,fused_y,← ratio,h (l-1) p K ok (by nlinarith) (by omega),
    h l (p-1) (K-n) r (by nlinarith) (by omega)]

theorem PairMatch.dw (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (h : PairMatch Z O R F j y w u v a (t-1) c d) :
    PairMatch Z O R F j y (W.L (-1) w) u v a t c d := by
  intro l p K ok high wt
  rw [ordered_w,fused_w R comm,h (l-1) p K ok high (by omega),
    h l (p-1) K ok high (by omega)]

#print axioms PairMatch.dy
#print axioms PairMatch.dw
end MonsterRoute.PowerSectors.Desc
end
