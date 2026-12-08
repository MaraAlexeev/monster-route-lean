import ReadSlope
import ExactSpacing

/-! The change of periods determines the entire normalized character.
One may supply any pair of convergent series representing the transformed
logarithmic derivative near the cusp. Equality along the selected
sequence suffices after clearing denominators. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

def represents (a : disk 1) (v z : disk N) : Prop :=
  ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ hx : 0 < x, analyticValue a (nome 1 x) ≠ 0 →
    evaluate N (dual_pos hx) z =
      (1 + scale x^2 * (logSlope a x - 1)) * evaluate N (dual_pos hx) v

theorem transfer_on (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {K : ℕ} (pk : 0 < K) (lift : disk N → disk K)
    (same : ∀ {x : ℝ} (hx : 0 < x) (f : disk N), evaluate K hx (lift f) = evaluate N hx f)
    {v z : disk K}
    (rep : represents (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) v z) :
    ∃ d c : disk N, d.val ≠ 0 ∧ d.val * Z s V.conformalVector = c.val * Z s V.vacuum ∧
      (lift d).val * z.val = (lift c).val * v.val := by
  have fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩
  obtain ⟨D,P,big,inv,R,sub,_,x,hx,lim,h⟩ := hot_trace sr g fin hol pos per
  obtain ⟨H,nz,w,control⟩ := scalar_solution pos per sr hol s
  have t : simpleAt g N H := by
    intro K p q hp _ le u hu b hb j ph r hr live
    apply pass_relation s per control
    simp only [sqMode_of_mem_grading V hu,Int.toNat_natCast]
    exact simple_ward s per hp hu hb ph r hr _ (cut_at V hu hb (by unfold width; omega))
      live _ (fun i hi => cut_at V hu hb (K := K) (by omega) _ (by omega))
  refine ⟨_,_,fun e => nz (Subtype.ext e),control V.conformalVector _ _ _ (formal_ward s per),?_⟩
  suffices lift (H V.vacuum) * z - lift (H V.conformalVector) * v = 0 from
    congrArg Subtype.val (sub_eq_zero.mp this)
  by_contra bad
  have cold := dual_cold hx lim
  have near : Tendsto x atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall hx⟩
  obtain ⟨i,ne,nonzero,read⟩ := ((eventually_nonzero (fun i => dual_pos (hx i)) cold pk _ bad).and
    ((eventually_nonzero (fun i => dual_pos (hx i)) cold pos _ nz).and (near.eventually rep))).exists
  let F := (evaluate N (dual_pos (hx i))).toLinearMap.comp H
  have vac : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have u : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
  have r := rotates_of_lambert (lambert_rotation N) s pos per sr hol H w t _ (hx i) D P inv
  have e := (h i).2 ((F.comp (dilate V (x i))).comp (gradeLE V D).subtype)
    (fun a ha => r a (sub ha)) (by
      simp only [LinearMap.comp_apply,returns V P inv vac,dilate_vac]; exact nonzero)
  simp only [LinearMap.comp_apply,returns V P inv vac,returns V P inv u,dilate_vac] at e
  have f := rescale_energy charge (hx i) F nonzero
  rw [e] at f
  have k := read (hx i) (h i).1
  rw [← f,add_sub_cancel] at k
  apply ne
  rw [map_sub,map_mul,map_mul,k,same,same]
  change F V.vacuum * (F V.conformalVector / F V.vacuum * _) - F V.conformalVector * _ = 0
  rw [← mul_assoc,mul_div_cancel₀ _ (show F V.vacuum ≠ 0 from nonzero),sub_self]

theorem transfer (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {v z : disk N}
    (rep : represents (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) v z) :
    ∃ d c : disk N, d.val ≠ 0 ∧ d.val * Z s V.conformalVector = c.val * Z s V.vacuum ∧
      d.val * z.val = c.val * v.val :=
  transfer_on s pos per sr hol charge pos id (fun _ _ => rfl) rep

#print axioms transfer_on
#print axioms transfer
end MonsterRoute.Heat.Twining
end

/-! Compare every level and recover the spacing of a pole. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

theorem character_comparison (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {v z : disk N} {h : ℂ} (unit : constantCoeff v.val ≠ 0)
    (levels : ∀ n, coeff n z.val = (h+(n:ℂ)/N)*coeff n v.val)
    (rep : represents (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) v z) :
    s.w = h ∧ ∀ n, coeff n v.val = (coeff 0 v.val / coeff 0 (Z s V.vacuum)) *
      coeff n (Z s V.vacuum) := by
  obtain ⟨d,c,dn,cross,eq⟩ := transfer s pos per sr hol charge rep
  have t := (read_cross dn (vacuum_unit s) cross).symm.trans (read_cross dn unit eq)
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
    conformal_level,levels,Nat.cast_zero,zero_div,add_zero,add_zero,
    mul_div_cancel_right₀ _ (by rw [coeff_zero_eq_constantCoeff_apply]; exact vacuum_unit s),
    mul_div_cancel_right₀ _ (by rwa [coeff_zero_eq_constantCoeff_apply])] at t
  refine ⟨t,fun n => recover_level pos dn (vacuum_unit s) cross
    (fun i _ => conformal_level s i) (fun i _ => t.symm ▸ levels i) ?_⟩
  rw [eq,sub_self]
  exact Submodule.zero_mem _

theorem pole_spacing (s : Sample g N) (pos : 0 < N) (per : g^N = 1) (ord : orderOf g = N)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    (nz : s.w ≠ 0) {b : ℕ} {v z : disk N} (unit : constantCoeff v.val ≠ 0)
    (levels : ∀ n, coeff n z.val = (1-(b:ℂ)/N+(n:ℂ)/N)*coeff n v.val)
    (sparse : ∀ n, coeff n v.val ≠ 0 → b ∣ n)
    (rep : represents (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) v z) :
    b = 1 ∧ s.w = 1 - 1/(N:ℂ) := by
  obtain ⟨e,t⟩ := character_comparison s pos per sr hol charge unit levels rep
  have one : b = 1 := by
    apply exact_spacing s pos ord sr nz
    intro n ne
    apply sparse
    rw [t]
    exact mul_ne_zero (div_ne_zero (by rwa [coeff_zero_eq_constantCoeff_apply])
      (by rw [coeff_zero_eq_constantCoeff_apply]; exact vacuum_unit s)) ((occupied_iff s n).mp ne)
  exact ⟨one,by simpa [one] using e⟩

#print axioms character_comparison
#print axioms pole_spacing
end MonsterRoute.Heat.Twining
end
