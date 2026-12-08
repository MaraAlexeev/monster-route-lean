import EnergyReading

/-! Coefficients of the two distinguished traces at every level. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

open PowerSeries
variable (s : Sample g N)

theorem vacuum_level (m : ℕ) :
    coeff m (Z s V.vacuum) = (finrank ℂ (piece s m) : ℂ) := by
  let : FiniteDimensional ℂ (piece s m) := s.twist.finrank _
  rw [readZ,keep_eq s V.vacuum_mem,show ((0:ℤ)-1)*N = -(N:ℤ) by ring]
  have t : block s m m (s.twist.YM V.vacuum (-(N:ℤ))) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change internalProjTo s.twist.isInternal _ (s.twist.YM V.vacuum (-(N:ℤ)) x.val) = x
    rw [s.twist.vacuum_YM,ite_eq_left rfl]
    exact internalProjTo_coe s.twist.isInternal _ x
  rw [tr,LinearMap.comp_apply,t,LinearMap.trace_id]

theorem conformal_level (m : ℕ) :
    coeff m (Z s V.conformalVector) =
      (s.w+(m:ℂ)/N) * coeff m (Z s V.vacuum) := by
  rw [readZ,readZ,keep_eq s V.vacuum_mem,keep_eq s V.conformal_mem,
    show ((0:ℤ)-1)*N = -(N:ℤ) by ring,show ((2:ℤ)-1)*N = N by ring,← smul_eq_mul,← map_smul]
  apply tr_eq
  intro x hx
  rw [LinearMap.smul_apply,s.twist.vacuum_YM,s.twist.L0_weight _ _ hx]
  simp [level]

theorem occupied_iff (m : ℕ) : piece s m ≠ ⊥ ↔ coeff m (Z s V.vacuum) ≠ 0 := by
  let : FiniteDimensional ℂ (piece s m) := s.twist.finrank _
  rw [vacuum_level]
  constructor
  · intro h
    have : Nontrivial (piece s m) := Submodule.nontrivial_iff_ne_bot.mpr h
    exact Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := piece s m)).ne'
  intro h eq
  rw [eq] at h
  simp at h

#print axioms conformal_level
#print axioms occupied_iff
end MonsterRoute.Heat
