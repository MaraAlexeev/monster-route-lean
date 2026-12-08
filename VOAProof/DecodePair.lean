import RecoverDiagonal
import InteriorBlock

/-! A sufficient test for decoding one outgoing state. It only
involves the fixed probe and the prescribed single readings. -/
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
open Fractional.Jet (J)
variable {Z}

open Fractional.Recovery
variable {j : Fin n} (D : Reader z b Z r j)
    {X : Type} [AddCommGroup X] [Module ℂ X]

theorem Reader.decode_pair (c : ℕ) (S : Single B X A) (x : X)
    {t : ℤ} {w : B} (tw : w ∈ W.grading t) (h : ℂ)
    (f : ℤ → piece s r j)
    (wt : ∀ q : ℤ, (f q).val ∈ s.twist.weight (h+t-q/n-1))
    (cut : ∀ q ≥ bound n 0 h t, f q = 0)
    (off : ∀ m q : ℤ, (m+(D.index*c:ℕ))%n ≠ 0 → Z.val ((m:ℂ)/n) D.u (f q).val = 0)
    (law : ∀ l K q : ℤ, (K+(D.index*c:ℕ))%n = 0 → bound n 0 h D.degree ≤ K →
      J l (-1) (fun i => Z.val (((l*n+K-i*n:ℤ):ℂ)/n) D.u (f (q+i*n)).val) =
        J ((K:ℂ)/n) 1 (fun i => S (K+q-i*n) (W.smul D.u (l+i) w) x))
    (q : ℤ) : D.block c 0 S t h q w x = f q := by
  let d := h+t-q/n-1
  let E := D.window d
  let y : sliceAt s r j d := ⟨f q,wt q⟩
  change (sliceAt s r j d).subtype (E.decode (fun m =>
    bounded W n (D.index*c) S D.u (D.degree+t) (bound n 0 h D.degree)
      (bound n 0 h t) m.val q w x)) = (sliceAt s r j d).subtype y
  apply congrArg (sliceAt s r j d).subtype
  refine Eq.trans ?_ (E.left y)
  apply congrArg E.decode
  funext m
  change bounded W n (D.index*c) S D.u (D.degree+t) (bound n 0 h D.degree) (bound n 0 h t) m.val q w x = Z.val ((m.val:ℂ)/n) D.u (f q).val
  rw [bounded]
  split
  next ok =>
    let a := max 0 (bound n 0 h D.degree-m.val)
    let K := m.val+a*n
    have ge : a ≤ a*(n:ℤ) := le_mul_of_one_le_right (by unfold a;omega) (by omega)
    have high : bound n 0 h D.degree ≤ K := by unfold K a at *;omega
    have phase : (K+(D.index*c:ℕ))%n = 0 := by
      rw [show K+((D.index*c:ℕ):ℤ) = m.val+(D.index*c:ℕ)+a*n by unfold K;ring,
        Int.add_mul_emod_self_right,ok]
    let Y := fun p q : ℤ => Z.val ((p:ℂ)/n) D.u (f q).val
    have eq := recover_diagonal (W := W) pos (fun v k => S k v x) Y D.u w (D.degree+t) K
      (bound n 0 h t) (m.val+q)
      (fun i hi k => by simp only [product_stop D.hom tw i hi,map_zero,LinearMap.zero_apply])
      (fun p q hq => by simp [Y,cut q hq])
      (fun l q _ => law l K q phase high) (bound n 0 h t-q).toNat (-a) q
      (by unfold K;ring) (by omega)
    rw [show -a*(n:ℤ)+K = m.val by unfold K;ring] at eq
    rw [eval_expand]
    exact eq
  next miss => exact (off m.val q miss).symm

#print axioms Reader.decode_pair
end MonsterRoute.PowerSectors.Desc
end
