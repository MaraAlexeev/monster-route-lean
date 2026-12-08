import ScalarSolution
import ColdReading

/-! Numerical Ward equations have unique normalized solutions at
every sufficiently low temperature, simultaneously on all states. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

open Offset PowerSeries

theorem evaluate_ward {x : ℝ} (hx : 0 < x) {H : A →ₗ[ℂ] disk N}
    (h : wardAt g N (AlgHom.id ℂ (disk N)) H) (a : ℂ) :
    numerical V g N x (a • ((evaluate N hx).toLinearMap.comp H)) := by
  intro D p q hp hq le u hu v hv j phase r hr
  have t := congrArg (evaluate N hx) (h D p q hp hq le u hu v hv j phase r hr)
  simp only [map_zero,map_add,map_sum,map_mul,AlgHom.id_apply,evaluate_coefficient] at t
  simpa only [LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,smul_eq_mul,
    mul_left_comm _ a,← mul_sum,← mul_add,mul_zero] using congrArg (fun z => a*z) t

theorem unique_numerical {H : A →ₗ[ℂ] disk N}
    (h : wardAt g N (AlgHom.id ℂ (disk N)) H)
    (eq : ∀ u, controls g (H V.vacuum) u (H u))
    {x : ℝ} (hx : 0 < x) (ne : evaluate N hx (H V.vacuum) ≠ 0) :
    ∃! F, numerical V g N x F ∧ F V.vacuum = 1 := by
  let a := evaluate N hx (H V.vacuum)
  refine ⟨_,⟨evaluate_ward hx h a⁻¹,inv_mul_cancel₀ ne⟩,?_⟩
  rintro F ⟨sol,vac⟩
  have w : wardAt g N (evaluate N hx) F := by
    unfold wardAt
    simp only [evaluate_coefficient]
    exact sol
  ext u
  change F u = a⁻¹ * evaluate N hx (H u)
  have t := eq u _ _ _ w
  rw [vac,mul_one] at t
  rw [← t,← mul_assoc,inv_mul_cancel₀ (show a ≠ 0 from ne),one_mul]

theorem eventually_nonzero {ι : Type} {l : Filter ι} {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (cold : Tendsto x l atTop) (pos : 0 < N) (d : disk N) (dn : d ≠ 0) :
    ∀ᶠ i in l, evaluate N (hx i) d ≠ 0 := by
  have n : Tendsto (fun i => nome N (x i)) l (𝓝 0) := by
    have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (cold.atTop_div_const (show (0:ℝ) < N by exact_mod_cast pos))
    simpa [Function.comp_def,nome,neg_div] using (Complex.continuous_ofReal.continuousAt.tendsto.comp t)
  have t := leading_limit n (fun i => nome_ne _ _) (nome_ne N 1) (at_reads one_pos d)
    (fun i => at_reads (hx i) d) (k := initial d.val) (coeff_of_lt_order_toNat (φ := d.val))
  filter_upwards [t.eventually_ne (coeff_order (show d.val ≠ 0 from fun e => dn (Subtype.ext e)))] with i h
  exact fun e => h (div_eq_zero_iff.mpr (Or.inl e))

theorem cold_solutions (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) :
    ∀ᶠ x : ℝ in atTop, ∃! F, numerical V g N x F ∧ F V.vacuum = 1 := by
  obtain ⟨H,nz,h,eq⟩ := scalar_solution pos per sr hol s
  let y := fun x : ℝ => max x 1
  have hy (x) : 0 < y x := lt_of_lt_of_le one_pos (le_max_right _ _)
  have cold : Tendsto y atTop atTop := tendsto_atTop_mono (fun x => le_max_left x 1) tendsto_id
  filter_upwards [eventually_nonzero hy cold pos _ nz,eventually_ge_atTop (1:ℝ)] with x ne le
  simpa only [y,max_eq_left le] using unique_numerical h eq (hy x) ne

#print axioms cold_solutions
#check cold_solutions
end MonsterRoute.Heat
