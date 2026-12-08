import ShiftRealization

/-! Average a finite order linear map, after removing the desired eigenvalue.
Every operator commuting with the map also commutes with the projection. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open scoped TensorProduct
open VOA.Moonshine
section
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def average (g : End ℂ M) : End ℂ M :=
  (30:ℂ)⁻¹ • ∑ n ∈ Finset.range 30, g^n

theorem average_comm (g f : End ℂ M) (h : ∀ x, g (f x) = f (g x)) (x) :
    average g (f x) = f (average g x) := by
  have p (n : ℕ) : (g^n) (f x) = f ((g^n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',End.mul_apply,End.mul_apply,ih,h]
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,p]

theorem average_mem (g : End ℂ M) (per : g^30 = 1) (x) :
    g (average g x) = average g x := by
  have t : ∑ n ∈ Finset.range 30, g^(n+1) = ∑ n ∈ Finset.range 30, g^n := by
    apply add_right_cancel (b := (1 : End ℂ M))
    have eq := (Finset.sum_range_succ' (fun n => g^n) 30).symm.trans
      (Finset.sum_range_succ (fun n => g^n) 30)
    simpa only [pow_zero,per] using eq
  have e := LinearMap.congr_fun t x
  simp only [LinearMap.sum_apply,pow_succ',End.mul_apply] at e
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,e]

theorem average_fix (g : End ℂ M) {x} (h : g x = x) :
    average g x = x := by
  have p (n : ℕ) : (g^n) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',End.mul_apply,ih,h]
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,p,Finset.sum_const,
    Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num
theorem average_eigen (g : End ℂ M) (per : g^30 = 1) (f : M → M)
    (c : ℂ) (ne : c ≠ 0) (e : ∀ y, g y = c • f y) (x) :
    average g (f x) = c⁻¹ • average g x := by
  have t := average_comm g g (fun _ => rfl) x
  rw [average_mem _ per,e,map_smul] at t
  exact (eq_inv_smul_iff₀ ne).mpr t
end

abbrev TargetSpace := LatModuleGen leech

def turn (i : ℕ) : End ℂ TargetSpace :=
  (zeta : ℂ)^i • leechDual.toLinearEquiv.toLinearMap

theorem turn_apply (i) (x) : turn i x = (zeta : ℂ)^i • leechDual x := rfl

theorem turn_period (i) : turn i ^ 30 = 1 := by
  have p (n : ℕ) (x) : (turn i ^ n) x = ((zeta : ℂ)^i)^n • (leechDual^n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',End.mul_apply,ih,turn_apply,map_smul,smul_smul,pow_succ',pow_succ' leechDual]
      rfl
  have h : leechDual^30 = 1 := leech_dual_order ▸ pow_orderOf_eq_one leechDual
  apply LinearMap.ext
  intro x
  rw [p,h,← pow_mul,Nat.mul_comm,pow_mul,zeta_primitive.pow_eq_one,one_pow,one_smul]
  rfl

theorem turn_fixed (i) (x) :
    turn i x = x ↔ leechDual x = ((zeta : ℂ)⁻¹)^i • x := by
  rw [turn_apply,inv_pow,eq_inv_smul_iff₀ (pow_ne_zero _ (zeta_primitive.ne_zero (by decide)))]

theorem project_eigen (i) (x) :
    average (turn i) (leechDual x) = ((zeta : ℂ)⁻¹)^i • average (turn i) x := by
  rw [inv_pow]
  exact average_eigen _ (turn_period i) leechDual _ (pow_ne_zero _ (zeta_primitive.ne_zero (by decide)))
    (turn_apply i) x

theorem project_mode (i) (u) (m : ℤ) (x) :
    average (turn i) (leechVOA.smul (shiftEmbedding.f u) m x) =
      leechVOA.smul (shiftEmbedding.f u) m (average (turn i) x) := by
  have h := (leech_dual_fixed _).mpr ⟨u,rfl⟩
  apply average_comm (turn i) (mode (leechVOA.Y (shiftEmbedding.f u)) m)
  intro y
  change turn i (leechVOA.smul (shiftEmbedding.f u) m y) =
    leechVOA.smul (shiftEmbedding.f u) m (turn i y)
  rw [turn_apply,turn_apply,leechDual.map_smul',h,PreVertexAlgebra.smul_smul_right]

#print axioms project_eigen
#print axioms project_mode
end MonsterRoute.Neighbour
