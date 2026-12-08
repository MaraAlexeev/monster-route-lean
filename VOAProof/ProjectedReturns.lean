import AxisGrid
import InteriorModes

/-! On the first column the finite calculation can be verified
against the actual identity twist of the destination. These are its
two projected return equations. -/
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


variable {e : ExtendsFixed g W} {pos : 0 < n} {per : g^n = 1}
    {data : ThreePoints F Q s r P z b}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    (law : RowProducts e z b F Q s r P pos per data Z)

theorem zero_lower (z : Aut W) (pos : 0 < n) :
    ∀ t, (zeroTwist z pos).weight t ≠ ⊥ → 0 ≤ t.re := by
  intro t ne
  change adjWeight W t ≠ ⊥ at ne
  by_cases int : ∃ m : ℤ, (m:ℂ) = t
  · obtain ⟨m,rfl⟩ := int
    rw [adjWeight_cast] at ne
    have a : 0 ≤ m := le_of_not_gt (fun h => ne (W.positivity m h))
    rw [Complex.intCast_re]
    exact_mod_cast a
  · exact False.elim (ne (adjWeight_eq_bot W (not_exists.mp int)))

def RowProducts.takeZero (law : RowProducts e z b F Q s r P pos per data Z) :
    B →ₗ[ℂ] piece s r ⟨0,pos⟩ :=
  P.codRestrict _ (fun x => by rw [← law.image]; exact ⟨x,rfl⟩)

include law

theorem RowProducts.take_grade (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (t y) (hy : y ∈ (zeroTwist z pos).weight t) :
    (law.takeZero y).val ∈ s.twist.weight t := by
  obtain ⟨_,axis⟩ := law.axes pz nb rb fx
  have w : W.L 0 y = t • y := (adjointModule W).L0_weight t y hy
  have a := axis.pass.stress y 0
  rw [w,map_smul,zero_add,one_mul] at a
  rw [Fractional.weight_iff]
  exact a.symm

theorem RowProducts.project_pair (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (L : B →ₗ[ℂ] A) (left : ∀ v, L (e.f v) = v.val) (u v : B) (q : ℤ) (matchPhase : u ∈ part z b⁻¹ ∨ v ∈ part z b) :
    Z.val ((q:ℂ)/n) (avg z n b⁻¹ u) (P v) =
      L (avg z n 1 ((zeroTwist z pos).YM u q v)) := by
  have hu := avg_mem pz (inv_ne_zero nb) (by rw [inv_pow,rb,inv_one]) u
  have hv := avg_mem pz nb rb v
  have h := law.axis_grid pz nb rb L left hu hv q
  rw [law.project_avg nb] at h
  refine h.trans (congrArg L ?_)
  change padded W n _ q _ = avg z n 1 (padded W n u q v)
  by_cases d : (n:ℤ) ∣ q
  · obtain ⟨m,rfl⟩ := d
    rw [mul_comm (n:ℤ),padded_at pos,padded_at pos]
    change W.smul (avg z n b⁻¹ u) m (avg z n b v) = avg z n 1 (W.smul u m v)
    rcases matchPhase with bu | bv
    · rw [avg_self pos (inv_ne_zero nb) bu,average_right bu]
    · rw [avg_self pos nb bv,average_left bv]
  · rw [padded_off _ d,padded_off _ d,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

#print axioms RowProducts.project_pair
end MonsterRoute.PowerSectors.Desc
end
