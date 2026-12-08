import BothDirections
import ZeroTwist

/-! Compare the projected identity twist with the return operators
on the whole first column, including the off-grid zeros. -/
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

theorem pull_exists (e : ExtendsFixed g W) :
    ∃ L : B →ₗ[ℂ] A, ∀ v, L (e.f v) = v.val := by
  obtain ⟨J,hJ⟩ := e.f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr e.inj)
  exact ⟨(sourceInclusion g).f.comp J,fun v =>
    congrArg (sourceInclusion g).f (LinearMap.congr_fun hJ v)⟩

theorem average_right {u} (hu : u ∈ part z b⁻¹) (v : B) (m : ℤ) :
    avg z n 1 (W.smul u m v) = W.smul u m (avg z n b v) := by
  change _ = mode (W.Y u) m (avg z n b v)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow,inv_one,one_smul,(z^j).map_smul',power hu,inv_pow,W.smul_smul_left,map_smul]
  rfl

theorem average_left {v} (hv : v ∈ part z b) (u : B) (m : ℤ) :
    avg z n 1 (W.smul u m v) = W.smul (avg z n b⁻¹ u) m v := by
  let L : B →ₗ[ℂ] B :=
    { toFun := fun w => W.smul w m v
      map_add' := fun x y => W.smul_add_left x y m v
      map_smul' := fun c x => W.smul_smul_left c x m v }
  change _ = L (avg z n b⁻¹ u)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow,inv_one,one_smul,(z^j).map_smul',power hv,inv_pow,inv_inv,W.smul_smul_right,map_smul]
  rfl

include law

theorem RowProducts.project_avg (nb : b ≠ 0) (x : B) : P (avg z n b x) = P x := by
  have t (j : ℕ) : P ((z^j) x) = b^j • P x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' z,Aut.mul_apply,law.phase,ih,smul_smul,pow_succ']
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [avg_val,map_smul,map_sum,t,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ nb),
    one_smul,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]

theorem RowProducts.axis_grid (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (L : B →ₗ[ℂ] A) (left : ∀ v, L (e.f v) = v.val)
    {u v} (hu : u ∈ part z b⁻¹) (hv : v ∈ part z b) (q : ℤ) :
    Z.val ((q:ℂ)/n) u (P v) = L ((zeroTwist z pos).YM u q v) := by
  by_cases d : (n:ℤ) ∣ q
  · obtain ⟨m,rfl⟩ := d
    obtain ⟨w,a,c⟩ := law.axis u hu v hv m
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    change _ = L (padded W n u _ v)
    rw [mul_comm (n:ℤ),padded_at pos,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ nn,a]
    change w.val = L (W.smul u m v)
    rw [c,left]
  change _ = L (padded W n u q v)
  rw [padded_off _ d,LinearMap.zero_apply,map_zero]
  by_contra ne
  have hx : P v ∈ piece s r ⟨0,pos⟩ := by
    rw [← law.image]
    exact ⟨v,rfl⟩
  have fx : r (P v) = (1:ℂ) • P v := by simpa using End.mem_eigenspace_iff.mp hx
  obtain ⟨m,h,x,t,wx,ax,nx,eq⟩ := support_from_weights pos law.row one_ne_zero
    (one_pow n) pz nb rb Z hu fx ne
  obtain ⟨l,hl⟩ := law.row.weight ⟨0,pos⟩ h x wx
    (End.mem_eigenspace_iff.mpr (by simpa using ax)) nx
  simp only [Nat.cast_zero,mul_zero,zero_div,zero_add] at hl
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  apply d
  refine ⟨m+l-t-1,?_⟩
  have a := (div_eq_iff nn).mp eq
  rw [hl,mul_comm] at a
  exact_mod_cast a

#print axioms RowProducts.axis_grid
end MonsterRoute.PowerSectors.Desc
end
