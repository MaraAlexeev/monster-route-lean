import MovingFour
import PairFits

/-! Opposite charges supply both contractions of the four-point
identity. No auxiliary choice of lifts is needed in the resulting test. -/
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

theorem primary_fits
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (nonneg : 0 ≤ s.w.re)
    (fx : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (R : B →ₗ[ℂ] A) (back : ∀ v, R (e.f v) = v.val)
    (nb : b ≠ 0) {h : ℂ} (nh : h ≠ 0) {j : ℕ} (phase : h^i = Fractional.root n ^ j)
    {a t c : ℤ} {d : ℕ} {y w : B} {u v : A}
    (ay : y ∈ W.grading a) (by' : y ∈ part z b⁻¹) (hy : W.L 1 y = 0)
    (tw : w ∈ W.grading t) (bw : w ∈ part z b) (hw : W.L 1 w = 0)
    (cu : u ∈ V.grading c) (bu : u ∈ part g h⁻¹) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (bv : v ∈ part g h) (hv : V.L 1 v = 0) :
    PairMatch (Z) (outgoing axis per (-1)) R F j y w u v a t c d := by
  intro l p K ok high wt
  have allowed : Residue.Allowed (g^i) n v K := by
    refine ⟨j,?_,ok⟩
    rw [← phase_eq,← phase,mem]
    exact power bv i
  have yr (q : ℤ) : W.smul y q w ∈ LinearMap.range e.f := by
    apply (fx _).mp
    exact fixed.mp (by simpa only [inv_mul_cancel₀ nb] using multiply by' bw q)
  choose S ys using yr
  have vr (q : ℤ) : g (V.smul v q u) = V.smul v q u :=
    fixed.mp (by simpa only [mul_inv_cancel₀ nh] using multiply bv bu q)
  let M := p*n-K
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have m : (M:ℂ)/n = p-(K:ℂ)/n := by
    unfold M
    push_cast
    rw [sub_div,mul_div_cancel_right₀ _ nn]
  have eq := moving_four axis per iv rd iq rq norm nonneg ay hy tw hw bw cu hu dv hv
    l K M allowed high (by unfold M;rw [wt];ring)
    (fun r => S (l+r)) (fun r => ys _) (fun r => ⟨_,fixed_mem g (vr (l+c+d-a-t+r))⟩) (fun _ => rfl)
  rw [m,← wt] at eq
  refine eq.trans ?_
  refine Jet.congr fun r => ?_
  rw [fusedAt,← ys (l+r),back]

#print axioms primary_fits
end MonsterRoute.PowerSectors.Desc
end
