import SourcePair
import TestTranslation

/-! Ordered four-point association for arbitrary homogeneous external
states in opposite phases, on the original row. -/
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


variable {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)

theorem descendant_fits
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (nonneg : 0 ≤ s.w.re)
    (fx : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (R : B →ₗ[ℂ] A) (back : ∀ v, R (e.f v) = v.val)
    (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (oneV : ∀ x, x ∈ V.grading 1 → V.L 1 x = 0)
    (one : ∀ x, x ∈ W.grading 1 → W.L 1 x = 0)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {h : ℂ} (nh : h ≠ 0) (rh : h^n = 1) {j : ℕ} (phase : h^i = Fractional.root n ^ j)
    {a t c d : ℤ} {y w : B} {u v : A}
    (ay : y ∈ W.grading a) (by' : y ∈ part z b⁻¹)
    (tw : w ∈ W.grading t) (bw : w ∈ part z b)
    (cu : u ∈ V.grading c) (bu : u ∈ part g h⁻¹)
    (dv : v ∈ V.grading d) (bv : v ∈ part g h) :
    PairMatch (Z) (outgoing axis per (-1)) R F j y w u v a t c d := by


  have base (m x) (mx : x ∈ V.grading m) (bx : x ∈ part g h) (hx : V.L 1 x = 0) :
      TestsAll (Z) (outgoing axis per (-1)) R z F j b h m x := by
    intro a t c y w u ay by' tw bw cu bu
    by_cases neg : m < 0
    · rw [eq_zero_neg_grade V neg mx]
      intro l p K _ _ _
      simp only [orderedRead,fusedRead,Fractional.Jet.J,orderedAt,fusedAt,map_zero,smul_zero,
        finsum_zero]
    lift m to ℕ using (by omega : 0 ≤ m)
    exact source_fits axis per iv rd iq rq norm nonneg fx R back comm oneV one pz nb rb
      nh rh phase ay by' tw bw cu bu mx bx hx
  have all : TestsAll (Z) (outgoing axis per (-1)) R z F j b h d v := phase_induction pos per nh rh oneV
    (D := TestsAll (Z) (outgoing axis per (-1)) R z F j b h) base
    (fun m x _ mx bx hx _ _ ih => by
      intro a t c y w u ay by' tw bw cu bu
      exact PairMatch.add_v (base m x mx bx hx ay by' tw bw cu bu)
        (TestsAll.translate comm ih ay by' tw bw cu bu)) d v dv bv
  exact all ay by' tw bw cu bu

#print axioms descendant_fits
end MonsterRoute.PowerSectors.Desc
end
