import HorizontalOrder

/-! Apply the four-point exchange at every intermediate weight
in the ordered product. The two binomial powers add. -/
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
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

open Fractional.Jet (J)
variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)

theorem fold_four {a b' c : ℤ} {d : ℕ} {y w : B} {u v : A}
    (hy : W.L 1 y = 0) (mw : w ∈ W.grading b') (hw : W.L 1 w = 0)
    (cu : u ∈ V.grading c) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (hv : V.L 1 v = 0) (l L : ℤ) (K M X : ℂ)
    (gap : L = l+c+d-a-b') (wt : K+M+l = (a:ℂ)+b'+c-d-2)
    (align : X = K+b'-a-c+d) :
    J l (-1) (fun j => F.form ((Z).val (K+l-j) y
      ((outgoing axis per (-1)).val (M+j) w u)) v) =
      turn ((b':ℂ)+c) • J L (-1)
        (horizontalPair (P := P) (Q := Q) H y w u v M (X+L)) := by
  let f := horizontalPair (P := P) (Q := Q) H y w u v M (X+L)
  obtain ⟨N,top⟩ := (horizontalIO s pos per).property.truncation u (P w) M
  have cut (i : ℕ) (hi : N.toNat ≤ i) : f i = 0 := by
    have z : horizontal s (M+i) u (P w) = 0 := by
      have t := top i (by omega) 0
      rw [Int.cast_natCast] at t
      exact t
    simp [f,horizontalPair,z]
  have eq : (L:ℂ) = l+((c:ℂ)+d-a-b') := by rw [gap];push_cast;ring
  conv_rhs => rw [show J (L:ℂ) (-1) f = J (l:ℂ) (-1) (fun j => J ((c:ℂ)+d-a-b') (-1) (fun r => f (j+r))) by rw [eq,Jet.split _ _ _ f _ cut],← Jet.scale]
  refine Jet.congr fun j => ?_
  let h := (b':ℂ)+c-(M+j)-1
  have e := exchange_four (a := a) axis per iv rd iq rq hy mw hw cu hu dv hv h
  dsimp only at e
  rw [show (b':ℂ)+c-h-1 = M+j by unfold h;ring,
    show (a:ℂ)+h-d-1 = K+l-j by unfold h;linear_combination -wt,
    show h-a-1+d = X+L-j by unfold h;rw [align,eq];linear_combination -wt] at e
  refine e.trans ?_
  apply congrArg (turn ((b':ℂ)+c) • ·)
  unfold J
  refine finsum_congr fun r => ?_
  simp only [f,horizontalPair,Nat.cast_add,← sub_sub,add_assoc,eq]

#print axioms fold_four
end MonsterRoute.PowerSectors.Desc
end
