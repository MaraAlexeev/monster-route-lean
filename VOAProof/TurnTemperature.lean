import HotTrace
import SimpleWard
import VOA.Modularity.SqModeLinear

/-! A sufficient change-of-periods identity. It involves only
the linear equations. No modularity or convergence of twisted
characters is assumed. The change of periods itself remains an input. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

def dual (x : ℝ) := (2*Real.pi)^2/x

theorem dual_pos {x : ℝ} (hx : 0 < x) : 0 < dual x := by unfold dual; positivity

theorem dual_cold {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) (lim : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => dual (x i)) atTop atTop := by
  have t : Tendsto x atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall hx⟩
  simpa only [dual,div_eq_mul_inv,Function.comp_def] using
    (tendsto_inv_nhdsGT_zero.comp t).const_mul_atTop (show 0 < (2*Real.pi)^2 by positivity)

theorem dilate_vac (x : ℝ) : dilate V x V.vacuum = V.vacuum := by
  rw [dilate,diag_on V _ (vacuum_mem_sqWeightSpace_zero V)]
  simp

theorem dilate_shift (charge : V.centralCharge = 24) (x : ℝ) :
    dilate V x (V.conformalVector-V.vacuum) =
      ((scale x)^2)⁻¹ • (V.conformalVector-V.vacuum) := by
  have vac := vacuum_mem_sqWeightSpace_zero V
  rw [mem_sqWeightSpace_iff,Nat.cast_zero,zero_smul] at vac
  have t : V.conformalVector-V.vacuum ∈ sqWeightSpace V 2 := by
    rw [mem_sqWeightSpace_iff,map_sub,Lsq_zero_conformalVector,vac,charge,smul_sub]
    norm_num
  rw [dilate,diag_on V _ t]
  norm_num

def simpleAt (g : Aut V) (N : ℕ) (H : A →ₗ[ℂ] disk N) : Prop :=
  ∀ (D p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
    ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
    ∀ r : Fin N, ((r.val:ℤ)+j)%N = 0 → ∀ live : 0 < r.val,
      H (circle V u v (-1) (((((p:ℤ)-1)*N+r.val:ℤ):ℂ)/N) (D+2)) +
        ∑ m ∈ range (width D), simpleCoeff r live m * H (sqMode V m u v) = 0

/-- The analytic input. Rotate the argument and the two pole equations
should give the inserted equations in every finite window. -/
def rotates (g : Aut V) (pos : 0 < N) : Prop :=
  ∀ H : A →ₗ[ℂ] disk N, wardAt g N (AlgHom.id ℂ (disk N)) H → simpleAt g N H →
    ∀ (x : ℝ) (hx : 0 < x) (D : ℕ) (P : A →ₗ[ℂ] gradeLE V D), retracts V P →
    obeys (rows P g pos) (evaluate 1 hx)
      ((((evaluate N (dual_pos hx)).toLinearMap.comp H).comp (dilate V x)).comp
        (gradeLE V D).subtype)

theorem rescale_energy (charge : V.centralCharge = 24) {x : ℝ} (hx : 0 < x)
    (F : A →ₗ[ℂ] ℂ) (nz : F V.vacuum ≠ 0) :
    F V.conformalVector / F V.vacuum - 1 = scale x ^ 2 *
      (F (dilate V x V.conformalVector) / F V.vacuum - 1) := by
  have t := congrArg F (dilate_shift charge x)
  rw [map_sub,dilate_vac,map_sub,map_smul,map_sub,smul_eq_mul] at t
  have n := pow_ne_zero 2 (nonzero hx)
  have eq := (inv_mul_eq_iff_eq_mul₀ n).mp t.symm
  field_simp
  linear_combination eq

theorem slope_of_rotation (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    (turn : rotates g pos) :
    ∃ x : ℕ → ℝ, (∀ i, 0 < x i) ∧ Tendsto x atTop (𝓝 0) ∧
      (∀ i, analyticValue (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩))
        (nome 1 (x i)) ≠ 0) ∧
      Tendsto (fun i => scale (x i)^2 *
        (logSlope (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) (x i) - 1))
        atTop (𝓝 (s.w-1)) := by
  have fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩
  obtain ⟨D,P,big,inv,R,sub,_,x,hx,lim,h⟩ := hot_trace sr g fin hol pos per
  obtain ⟨H,nz,w,t⟩ := both_poles pos per sr hol s
  have cold := dual_cold hx lim
  let F i := (evaluate N (dual_pos (hx i))).toLinearMap.comp H
  have sol (i) : numerical V g N (dual (x i)) (F i) := by
    simpa only [one_smul] using evaluate_ward (dual_pos (hx i)) w 1
  obtain ⟨k,hk⟩ := eventually_atTop.1 (eventually_nonzero (fun i => dual_pos (hx i)) cold pos _ nz)
  have ne (i : ℕ) : F (i+k) V.vacuum ≠ 0 := hk _ (by omega)
  refine ⟨x,hx,lim,fun i => (h i).1,(tendsto_add_atTop_iff_nat k).mp ?_⟩
  have l := cold_energy (fun i => dual_pos (hx (i+k))) ((tendsto_add_atTop_iff_nat k).mpr cold)
    (fun i => F (i+k)) (fun i => sol (i+k)) ne s pos per sr hol
  refine (l.sub_const 1).congr' (Eventually.of_forall fun i => ?_)
  have v : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have u : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
  have r := turn H w t _ (hx (i+k)) D P inv
  have e := (h (i+k)).2 (((F (i+k)).comp (dilate V (x (i+k)))).comp (gradeLE V D).subtype)
    (fun a ha => r a (sub ha)) (by
      simp only [LinearMap.comp_apply,returns V P inv v,dilate_vac]; exact ne i)
  simp only [LinearMap.comp_apply,returns V P inv v,returns V P inv u,dilate_vac] at e
  exact (rescale_energy charge (hx (i+k)) _ (ne i)).trans
    (congrArg (fun y => scale (x (i+k)) ^ 2 * (y - 1)) e)

#print axioms slope_of_rotation
#check slope_of_rotation
end MonsterRoute.Heat.Twining
end
