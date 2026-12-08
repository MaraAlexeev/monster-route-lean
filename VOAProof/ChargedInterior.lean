import InteriorResidue

/-! Project the acting state onto the unique charge which can move
the source row to the target row. The resulting field has exactly
the support convention required of a vertical twisted action. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {j : Fin n} (D : Reader z b Z r j)

variable {k : ℕ} {X : Sample (g^k) n} {S : End ℂ X.carrier}
    (src : Row X S) (tgt : Row s r) (c : ℕ) (low : ℝ) (R : Single B X.carrier A)

theorem average_power (a : ℂ) (n t : ℕ) (v : B) :
    (z^t) (avg z n a v) = avg z n a ((z^t) v) := by
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul,← Aut.mul_apply,← Aut.mul_apply,← pow_add,← pow_add,add_comm t l]

theorem charge_residue (pos : 0 < n) {a : ℂ}
    (align : a^c = Fractional.root n ^ j.val) (q : ℤ) (l : ℕ)
    (index : (n:ℤ) ∣ q+((i:ℤ)-k)*j.val)
    (ph : (a^i/a^k)^c = Fractional.root n ^ l) : (q+l)%n = 0 := by
  have g := Fractional.primitive pos
  have nz := g.ne_zero pos.ne'
  rw [div_pow,pow_right_comm a i,pow_right_comm a k,align] at ph
  have h : Fractional.root n ^ (((i:ℤ)-k)*j.val) = Fractional.root n ^ l := by
    rw [mul_comm,zpow_mul,zpow_natCast,zpow_sub₀ (pow_ne_zero _ nz),zpow_natCast,zpow_natCast,ph]
  apply Int.emod_eq_zero_of_dvd
  rw [← g.zpow_eq_one_iff_dvd,zpow_add₀ nz,zpow_natCast,← h,← zpow_add₀ nz,
    g.zpow_eq_one_iff_dvd]
  exact index

def Reader.charged (a : ℂ) (q : ℤ) : B →ₗ[ℂ] piece X S j →ₗ[ℂ] piece s r j :=
  ((D.interior X c low R q).flip.comp (piece X S j).subtype).flip.comp (avg z n (a^i/a^k))

include src tgt in
theorem Reader.charged_support {a : ℂ} (pr : IsPrimitiveRoot a n)
    (align : a^c = Fractional.root n ^ j.val) (pz : z^n = 1)
    {l : ℕ} {v : B} (hv : v ∈ (z^c).twistedEigenspace n l) (q : ℤ)
    (off : (q+l)%n ≠ 0) : D.charged (S := S) c low R a q v = 0 := by
  apply LinearMap.ext
  intro x
  let b := a^i/a^k
  let w := avg z n b v
  change D.interior X c low R q w x.val = 0
  by_cases nw : w = 0
  · rw [nw,map_zero,LinearMap.zero_apply]
  have an := pr.ne_zero pos.ne'
  have bn : b ≠ 0 := div_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ an)
  have br : b^n = 1 := by
    unfold b
    rw [div_pow,pow_right_comm a i,pow_right_comm a k,pr.pow_eq_one,one_pow,one_pow,div_one]
  have bw := avg_mem pz bn br v
  rw [← Fractional.phase_eq,mem] at hv
  have ph : b^c = Fractional.root n ^ l := smul_left_injective ℂ nw (by
    change b^c • avg z n b v = _ • avg z n b v
    rw [← power bw,average_power,hv,map_smul])
  exact D.residue src tgt c low R w x.property q
    (fun idx => off (charge_residue (c := c) pos align q l idx ph))

#print axioms Reader.charged_support
end MonsterRoute.PowerSectors.Desc
end
