import QuasiRead
import QuasiLast
import QuarterSum

/-! Exchange the two opposite pairs of a four-point coefficient.
All four external states are quasi-primary. The intermediate state
can be any descendant, at any weight on any twist row. -/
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


variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)

theorem exchange_four {a m c : ℤ} {d : ℕ} {y w : B} {u v : A}
    (hy : W.L 1 y = 0) (mw : w ∈ W.grading m) (hw : W.L 1 w = 0)
    (cu : u ∈ V.grading c) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (hv : V.L 1 v = 0) (h : ℂ) :
    let q := (m:ℂ)+c-h-1
    let k := h-a-1+d
    F.form ((Z).val ((a:ℂ)+h-d-1) y ((outgoing axis per (-1)).val q w u)) v =
      turn ((m:ℂ)+c) • ∑ᶠ i : ℕ, (cbinom ((c:ℂ)+d-a-m) i * (-1:ℂ)^i) •
        horizontalPair (P := P) (Q := Q) H y w u v q k i := by
  intro q k
  have wm : w ∈ adjWeight W (m:ℂ) := by rwa [adjWeight_cast]
  have uc : u ∈ adjWeight V (c:ℂ) := by rwa [adjWeight_cast]
  have wt : (outgoing axis per (-1)).val q w u ∈ s.twist.weight h := by
    have e := VOA.Huang.FusionTop.mem_weight (outgoing axis per (-1)).property
      (α := m) (β := c) wm uc q
    rw [show (m:ℂ)+c-q-1 = h by unfold q;ring] at e
    exact e
  obtain ⟨r,_,low⟩ := lower_cut (s := s) pos per h
  obtain ⟨t,top⟩ := (horizontalIO s pos per).property.truncation u (P w) q
  let N := max r t.toNat
  have stop (i : ℕ) (hi : N ≤ i) : horizontal s (q+i) u (P w) = 0 := by
    have b := top i (by unfold N at hi;omega) 0
    rw [Int.cast_natCast] at b
    exact b
  let f := horizontalPair (P := P) (Q := Q) H y w u v q k
  have cut (i : ℕ) (hi : N ≤ i) : f i = 0 := by
    simp [f,horizontalPair,stop i hi]
  rw [lowered_pair H axis per iv rd iq rq mw hw hu dv hv y q h _ wt
      (N := N) (fun j hj => low _ wt j (by unfold N at hj;omega))]
  have eq := quarter_sum a d h q (2*m-q-2) N f cut
  dsimp only at eq
  rw [show h+q+1 = (m:ℂ)+c by unfold q;ring,
    show h-(a:ℂ)-1+d-(2*m-q-2) = (c:ℂ)+d-a-m by unfold q;ring] at eq
  rw [finsum_eq_sum_of_support_subset _ (s := range N)]
  · refine Eq.trans ?_ eq
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [show 2*h-((a:ℂ)+h-d-1)-2-j = k-j by unfold k;ring,
      read_out H axis per hy w u v (q+j) (k-j) (N := N) (fun i hi => by
        rw [show q+(j:ℂ)+i = q+((j+i:ℕ):ℂ) by push_cast;ring]
        exact stop _ (by omega))]
    simp only [f,horizontalPair,Nat.cast_add,← sub_sub,add_assoc]
    rfl
  intro i hi
  exact mem_range.mpr (lt_of_not_ge fun ge => hi (by change _ • f i = 0; rw [cut i ge,smul_zero]))

#print axioms exchange_four
end MonsterRoute.PowerSectors.Desc
end
