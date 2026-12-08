import FullPeriod
import LatticeTurns

/-! State the geometric result using only an integral isometry and
its complex matrix in an arbitrary integral basis. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest
open VOA.AffineGeneral.LatticeLie Module Fractional Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "Λ" => leech.carrier
variable {N : ℕ} {g : Aut leechVOA}

open Lifts

theorem no_fixed_currents (pn : 0 < N) (per : g^N = 1) (free : Free g) : FreeCurrents g := by
  have inc : leechVOA.grading 1 ≤ LinearMap.ker (avg g N 1) := by
    apply currents.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let t := ∑ i ∈ Finset.range N, Lifts.image (g^i) a
    have fix : Lifts.image g t = t := by
      change action g t = t
      unfold t
      rw [map_sum]
      have term (i : ℕ) : action g (Lifts.image (g^i) a) = Lifts.image (g^(i+1)) a := by
        rw [pow_succ',image_mul]; rfl
      simp_rw [term]
      have h := Finset.sum_range_succ' (fun i => Lifts.image (g^i) a) N
      rw [Finset.sum_range_succ,per,pow_zero] at h
      exact add_right_cancel h.symm
    have e := congrArg integralCurrent (free t fix)
    unfold t at e
    rw [map_sum,map_zero] at e
    have z := congrArg (leechVOA.grading 1).subtype e
    rw [map_sum,map_zero] at z
    apply LinearMap.mem_ker.mpr
    simp only [avg_val,one_pow,inv_one,one_smul,on_current]
    exact (congrArg (fun x => (N:ℂ)⁻¹ • x) z).trans (smul_zero _)
  intro x hx h
  exact (avg_self pn one_ne_zero (Products.fixed.mpr h)).symm.trans (LinearMap.mem_ker.mp (inc hx))

theorem lattice_order_pos (u : Λ ≃ₗ[ℤ] Λ) (iso : Lifts.Isometry u) : 0 < orderOf u := by
  obtain ⟨g,rfl⟩ := lift_isometry iso
  let v : action.range := ⟨action g,⟨g,rfl⟩⟩
  let : Finite action.range := finite_actions.to_subtype
  have t := orderOf_injective action.range.subtype Subtype.val_injective v
  change 0 < orderOf (action.range.subtype v)
  rw [t]
  exact orderOf_pos v

def complexMatrix (b : Basis Axis ℤ Λ) (u : Λ ≃ₗ[ℤ] Λ) : Matrix Axis Axis ℂ :=
  fun i j => (b.repr (u (b j)) i : ℂ)

theorem lattice_eigenvalue_of_check (checked : CheckedPeriods)
    (u : Λ ≃ₗ[ℤ] Λ) (iso : Lifts.Isometry u) (free : ∀ x, u x = x → x = 0)
    (b : Basis Axis ℤ Λ) {a : ℂ} (pr : IsPrimitiveRoot a (orderOf u)) :
    ∃ x : Axis → ℂ, x ≠ 0 ∧ (complexMatrix b u).mulVec x = a • x := by
  have pn := lattice_order_pos u iso
  obtain ⟨g,rfl⟩ := lift_isometry iso
  have fr : Free g := free
  have ord := exact_order fr
  have per : g^orderOf (action g) = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨y,hy,eq,ne⟩ := primitive_current_of_check checked pn ord fr (no_fixed_currents pn per fr) pr
  obtain ⟨d,h,rep⟩ := integral_basis b
  let w : leechVOA.grading 1 := ⟨y,hy⟩
  have t : currentMap g w = a • w := Subtype.ext eq
  have mat : complexMatrix b (action g) = LinearMap.toMatrix d d (currentMap g) := by
    ext i j
    rw [LinearMap.toMatrix_apply,h]
    have v : currentMap g (integralCurrent (b j)) = integralCurrent (action g (b j)) :=
      Subtype.ext (on_current g (b j))
    rw [v,rep]; rfl
  refine ⟨d.equivFun w,fun z => ne (congrArg Subtype.val (d.equivFun.injective (z.trans
    (map_zero d.equivFun).symm))),?_⟩
  rw [mat, ← map_smul, ← t]
  exact LinearMap.toMatrix_mulVec_repr d d (currentMap g) w

#print axioms lattice_eigenvalue_of_check
end MonsterRoute.Canonical.Quartic
