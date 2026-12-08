import InteriorModes

/-! A return used as a test has the correct support for the
vertical twist. This is needed even when evaluating a fixed state. -/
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

theorem return_residue (row : Row s r) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {x} (jx : x ∈ piece s r j) (q : ℤ) (live : Z.val ((q:ℂ)/n) D.u x ≠ 0) :
    (n:ℤ) ∣ q-(i:ℤ)*j.val := by
  have pr := Fractional.primitive pos
  have na := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have ra : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  obtain ⟨m,h,y,d,hy,ay,ny,eq⟩ := support_from_weights pos row na ra pz nb rb Z D.phase
    (End.mem_eigenspace_iff.mp jx) live
  obtain ⟨l,hl⟩ := row.weight j h y hy (End.mem_eigenspace_iff.mpr ay) ny
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [hl] at eq
  field_simp at eq
  refine ⟨m+l-d-1,?_⟩
  have a : (q:ℂ)-(i:ℂ)*j.val = (n:ℂ)*(m+l-d-1) := by linear_combination eq
  exact_mod_cast a

theorem Reader.test_support (row : Row s r) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (c : ℕ) (align : b^c = (Fractional.root n ^ j.val)^i)
    {x} (jx : x ∈ piece s r j) (q : ℤ) (miss : (q+(D.index*c:ℕ))%n ≠ 0) :
    Z.val ((q:ℂ)/n) D.u x = 0 := by
  by_contra live
  have pr := Fractional.primitive pos
  have nz := pr.ne_zero pos.ne'
  have a := return_residue D row pz nb rb jx q live
  rw [← pr.zpow_eq_one_iff_dvd,zpow_sub₀ nz,mul_comm (i:ℤ),
    zpow_mul,zpow_natCast,zpow_natCast,← align,div_eq_one_iff_eq (pow_ne_zero _ nb)] at a
  apply miss
  rw [← Int.dvd_iff_emod_eq_zero,← pr.zpow_eq_one_iff_dvd,zpow_add₀ nz,
    zpow_natCast,pow_mul,D.root,inv_pow,a,mul_inv_cancel₀ (pow_ne_zero _ nb)]

theorem adj_nonnegative {h} (ne : adjWeight V h ≠ ⊥) : 0 ≤ h.re := by
  by_cases int : ∃ m : ℤ, (m:ℂ) = h
  · obtain ⟨m,rfl⟩ := int
    rw [adjWeight_cast] at ne
    have a : 0 ≤ m := le_of_not_gt (fun t => ne (V.positivity m t))
    rw [Complex.intCast_re]
    exact_mod_cast a
  exact False.elim (ne (adjWeight_eq_bot V (not_exists.mp int)))

theorem Reader.probe_stop {h x} (hx : x ∈ s.twist.weight h)
    {low : ℝ} (le : low ≤ 0) (q : ℤ) (hq : Recovery.bound n low h D.degree ≤ q) :
    Z.val ((q:ℂ)/n) D.u x = 0 := by
  by_contra ne
  have wt := return_weight Z D.hom hx ((q:ℂ)/n)
  have a := le.trans (adj_nonnegative (fun e => ne (e.le wt)))
  have nn : (0:ℝ) < n := by exact_mod_cast pos
  have b : (n:ℝ)*(h.re+D.degree-low) ≤ q := Int.ceil_le.mp hq
  have t : h.re+D.degree-low ≤ (q:ℝ)/n := (le_div_iff₀ nn).mpr (by rwa [mul_comm])
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.intCast_re,
    ← Complex.ofReal_natCast,Complex.div_ofReal_re] at a
  linarith

#print axioms Reader.test_support
#print axioms Reader.probe_stop
end MonsterRoute.PowerSectors.Desc
end
