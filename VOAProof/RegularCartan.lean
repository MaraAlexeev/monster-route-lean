import RootIsometry
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie
open LieAlgebra Module
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable (K : VOA.IntegralLattice.{0}) (ev : K.Even) (pd : K.PosDef)
local notation "R" => Root K pd
local notation "V" => V1 K ev pd
local notation "E" => eV K ev pd
local notation "H" => hV K ev pd

local notation "T" => latticeCartan K ev pd

/-- Avoid a finite collection of zero sets simultaneously in an additive family. -/
theorem avoid {I A : Type} [AddCommGroup A] (w : I → A →+ ℤ)
    (h : ∀ i, ∃ x, w i x ≠ 0) (s : Finset I) : ∃ x, ∀ i ∈ s, w i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases z : w i x = 0
    · obtain ⟨y,hy⟩ := h i
      let n := (s.sup fun j => (w j y).natAbs) + 1
      refine ⟨(n:ℤ) • x + y,fun j hj => ?_⟩
      rw [map_add,map_zsmul,smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [z] using hy
      have b : (w j y).natAbs < n := Nat.lt_succ_of_le
        (Finset.le_sup (f := fun k => (w k y).natAbs) hj)
      have a := hx j hj
      intro t
      have u := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left t)
      rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] at u
      have := Nat.le_mul_of_pos_right n (show 0 < (w j x).natAbs by omega)
      omega
    · exact ⟨x,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ z) (hx j)⟩

theorem periodic_sum {A : Type} [AddCommGroup A] (u : ℕ → A) (n : ℕ) (h : u n = u 0) :
    ∑ j ∈ Finset.range n, u (j+1) = ∑ j ∈ Finset.range n, u j := by
  exact add_right_cancel ((Finset.sum_range_succ' u n).symm.trans
    ((Finset.sum_range_succ u n).trans (by rw [h])))

theorem regular_weight [Fintype R]
    (f : V1 K ev pd ≃ₗ⁅ℂ⁆ V1 K ev pd)
    (central : ∀ x, x ∈ T ↔ ∀ y, f y = y → ⁅x,y⁆ = 0)
    (comm : ∀ x y, f x = x → f y = y → ⁅x,y⁆ = 0)
    (σ : Equiv.Perm R) (cor : ∀ a, f (H a) = H (σ a))
    (iso : ∀ a b, K.form (σ a).val (σ b).val = K.form a.val b.val) :
    ∃ v : K.carrier, (∀ a : R, K.form v a.val ≠ 0) ∧
      ∀ a : R, K.form v (σ a).val = K.form v a.val := by
  classical
  let n := orderOf σ
  let F := f.toLieHom.toLinearMap
  let avg : Module.End ℂ (V1 K ev pd) := ∑ j ∈ Finset.range n, F ^ j
  let u (b : R) := ∑ j ∈ Finset.range n, ((σ ^ j) b).val
  have inv (b a : R) : K.form (u b) (σ a).val = K.form (u b) a.val := by
    have t := periodic_sum (fun j => K.form ((σ^j) b).val (σ a).val) n
      (by simp [n,pow_orderOf_eq_one])
    simp only [pow_succ',Equiv.Perm.mul_apply,iso] at t
    simpa only [u,map_sum,LinearMap.sum_apply] using t.symm
  have nz (a : R) : ∃ b : R, K.form (u b) a.val ≠ 0 := by
    by_contra! z
    apply root_outside K ev pd a
    apply (central _).mpr
    intro x hx
    have tx : x ∈ torusSpace K ev pd := (central x).mpr (fun y hy => comm x y hx hy)
    have vanish (x : V) (tx : x ∈ torusSpace K ev pd) : ⁅avg x,E a⁆ = 0 := by
      unfold torusSpace at tx
      induction tx using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨b,rfl⟩ := hv
        have powers (j : ℕ) : (F^j) (H b) = H ((σ^j) b) := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ',Module.End.mul_apply,ih,pow_succ',Equiv.Perm.mul_apply]
            exact cor _
        have t := congrArg (Int.cast : ℤ → ℂ) (z b)
        simp only [u,map_sum,LinearMap.sum_apply,Int.cast_sum,Int.cast_zero] at t
        simp only [avg,LinearMap.sum_apply,powers,sum_lie,hV_eV,← Finset.sum_smul,t,zero_smul]
      | zero => rw [map_zero,zero_lie]
      | add _ _ _ _ h k => rw [map_add,add_lie,h,k,add_zero]
      | smul _ _ _ h => rw [map_smul,smul_lie,h,smul_zero]
    have zero := vanish x tx
    have fix (j : ℕ) : (F^j) x = x := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ',Module.End.mul_apply,ih]; exact hx
    have val : avg x = (n:ℂ) • x := by simp [avg,LinearMap.sum_apply,fix,Nat.cast_smul_eq_nsmul]
    rw [val,smul_lie] at zero
    have pos : 0 < n := orderOf_pos σ
    rw [← lie_skew, (smul_eq_zero.mp zero).resolve_left (by exact_mod_cast pos.ne'),neg_zero]
  let S : AddSubgroup K.carrier := {
    carrier := {v | ∀ a : R, K.form v (σ a).val = K.form v a.val}
    zero_mem' := by simp
    add_mem' := fun hx hy a => by simp only [map_add,LinearMap.add_apply,hx a,hy a]
    neg_mem' := fun hx a => by simp only [map_neg,LinearMap.neg_apply,hx a] }
  let w (a : R) : S →+ ℤ := {
    toFun := fun x => K.form x.val a.val
    map_zero' := by simp
    map_add' := by simp }
  obtain ⟨v,hv⟩ := avoid w (fun a => by
    obtain ⟨b,hb⟩ := nz a
    exact ⟨⟨u b,inv b⟩,hb⟩) Finset.univ
  exact ⟨v.val,fun a => hv a (Finset.mem_univ _),v.property⟩

#print axioms regular_weight
end MonsterRoute.Periodic
