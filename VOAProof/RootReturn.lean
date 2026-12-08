import RootBlocks

/-! A cycle of components returns every root to its own line. -/
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.CartanLattices Alcove
set_option maxHeartbeats 1000000
open VOA.LatGen VOA.AffineGeneral.LatticeLie VOA.Moonshine
set_option synthInstance.maxSize 4096

theorem rigid_on_roots (v : E) (reg : ∀ x, B x x = 2 → B v x ≠ 0)
    (u : ∀ x : E, B x x = 2 → E)
    (iso : ∀ x hx y hy, B (u x hx) (u y hy) = B x y)
    (fix : ∀ x hx, B v (u x hx) = B v x) :
    ∀ x hx, u x hx = x := by
  let b (j) := u (simple j) (data_simple j).1
  let f : E →ₗ[ℤ] E := {
    toFun := fun x => ∑ j, x j • b j
    map_add' := by intro x y; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro t x
      change ∑ j, (t * x j) • b j = t • ∑ j, x j • b j
      rw [Finset.smul_sum]
      simp only [smul_smul] }
  have formula (x) : f x = ∑ j, x j • b j := rfl
  have right (x hx y) : B (u x hx) (f y) = B x y := by
    conv_rhs => rhs; rw [← basis_sum y]
    rw [formula]
    simp only [b,map_sum,map_smul,iso]
  have all (x y) : B (f x) (f y) = B x y := by
    conv_rhs => lhs; rw [← basis_sum x]
    rw [formula x]
    simp only [b,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,right]
  have fv (x) : B v (f x) = B v x := by
    conv_rhs => rhs; rw [← basis_sum x]
    rw [formula]
    simp only [b,map_sum,map_smul,fix]
  have idf := chamber_rigid v reg f all fv
  intro x hx
  by_contra ne
  have t := norm_two_le (sub_ne_zero.mpr ne)
  have e := right x hx x
  rw [idf] at e
  simp only [map_sub,LinearMap.sub_apply,Alcove.sym x (u x hx),iso,e] at t
  omega

theorem pair_block (v : triple.carrier) (i x hx) :
    triple.form v (br i x hx).val = B (v i) x := by
  change ∑ j, B (v j) (if i = j then x else 0) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
  · simp

theorem block_return {σ : Equiv.Perm Roots3} (iso : Preserves σ)
    (v : triple.carrier) (reg : ∀ a : Roots3, triple.form v a.val ≠ 0)
    (fix : ∀ a : Roots3, triple.form v (σ a).val = triple.form v a.val)
    (i) (back : Sends σ i i) : ∀ x hx, σ (br i x hx) = br i x hx := by
  choose u hu e using back
  have rr (x) (hx : B x x = 2) : B (v i) x ≠ 0 := by
    simpa only [pair_block] using reg (br i x hx)
  have ri (x hx y hy) : B (u x hx) (u y hy) = B x y := by
    simpa only [e,br_pair,ite_true] using iso (br i x hx) (br i y hy)
  have rf (x hx) : B (v i) (u x hx) = B (v i) x := by
    simpa only [e,pair_block] using fix (br i x hx)
  intro x hx
  rw [e]
  exact Subtype.ext (congrArg (block i) (rigid_on_roots _ rr u ri rf x hx))

theorem return_pow {σ : Equiv.Perm Roots3} (iso : Preserves σ)
    (v : triple.carrier) (reg : ∀ a : Roots3, triple.form v a.val ≠ 0)
    (fix : ∀ a : Roots3, triple.form v (σ a).val = triple.form v a.val)
    (n : ℕ) (i) (back : Sends (σ^n) i i) :
    ∀ x hx, (σ^n) (br i x hx) = br i x hx := by
  refine block_return ?_ v reg ?_ i back
  · clear back
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro a b
      rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,iso,ih]
  · clear back
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro a
      rw [pow_succ',Equiv.Perm.mul_apply,fix,ih]

#print axioms return_pow
end MonsterRoute.Periodic
