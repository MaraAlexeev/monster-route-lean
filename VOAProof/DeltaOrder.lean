import FirstTerm

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.Moonshine ModularForm
set_option maxHeartbeats 2800000

def scaleGL (d : ℕ) (p : 0 < d) := heckeScaleGL d p

theorem scale_det {d : ℕ} (p : 0 < d) : (scaleGL d p).det.val = d := by
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,scaleGL,heckeScaleGL_val]
  simp

theorem scale_coe {d : ℕ} (p : 0 < d) (z : ℍ) :
    ((scaleGL d p • z : ℍ):ℂ) = d*(z:ℂ) := by
  rw [scaleGL,← heckePoint_scale_eq_smul,coe_heckePoint]
  simp

theorem scale_q {d : ℕ} (p : 0 < d) (z : ℍ) :
    qPar (scaleGL d p • z) = qPar z ^ d := by
  unfold qPar Function.Periodic.qParam
  rw [scale_coe,← Complex.exp_nat_mul]
  congr 1
  ring

theorem scaled_jet {d : ℕ} (p : 0 < d) :
    Jet (fun z => damp (-(d:ℝ)) z * discriminant (scaleGL d p • z)) (if d = 1 then -24 else 0) := by
  have tri : scaleGL d p 1 0 = 0 := by simp [scaleGL]
  have t := (show Tendsto _ atImInfty _ from delta_jet).comp (tendsto_smul_atImInfty tri)
  have e (z : ℍ) : damp (-(d:ℝ)) z = (qPar z ^ d)⁻¹ := by
    rw [damp_neg,← damp_one,← damp_mul,mul_one]
  have lim : Tendsto (fun z => qPar z ^ (d-1)) atImInfty (𝓝 ((0:ℂ)^(d-1))) := q_zero.pow _
  have val : (-24:ℂ)*0^(d-1) = (if d = 1 then -24 else 0) := by
    split
    · subst d; simp
    · rw [zero_pow (by omega : d-1 ≠ 0),mul_zero]
  rw [← val]
  apply (t.mul lim).congr'
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply,scale_q,e]
  have a : qPar z ^ d = qPar z ^ (d-1) * qPar z := by
    rw [← pow_succ,Nat.sub_add_cancel p]
  rw [a]
  have n := q_ne z
  field_simp

theorem scale_level {d : ℕ} (p : 0 < d) (δ : SL(2,ℤ)) (div : (d:ℤ) ∣ δ 1 0) (z : ℍ) :
    discriminant (scaleGL d p • δ • z) =
      factor δ z ^ (12:ℤ) * discriminant (scaleGL d p • z) := by
  obtain ⟨u,e⟩ := div
  have h := δ.property
  rw [Matrix.det_fin_two,e] at h
  let γ := slOfDetOne (δ 0 0) ((d:ℤ)*δ 0 1) u (δ 1 1) (by linear_combination h)
  have eq : scaleGL d p * mapGL ℝ δ = mapGL ℝ γ * scaleGL d p := by
    apply Units.ext
    simp only [Units.val_mul,γ,mapGL_slOfDetOne_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleGL,Matrix.mul_apply,Fin.sum_univ_two,e] <;> ring
  have act : scaleGL d p • δ • z = γ • scaleGL d p • z := by
    change scaleGL d p • mapGL ℝ δ • z = mapGL ℝ γ • scaleGL d p • z
    rw [← mul_smul,eq,mul_smul]
  rw [act,discriminant_smul,scale_coe]
  have t : (γ 1 0:ℂ)*(d*(z:ℂ)) + γ 1 1 = factor δ z := by
    simp [γ,slOfDetOne,factor,e]
    ring
  rw [t]

theorem split_column (d : ℕ) (p : 0 < d) (δ : SL(2,ℤ)) :
    let g := d.gcd (δ 1 0).natAbs
    ∃ σ : SL(2,ℤ), (d:ℤ)*δ 0 0 = g*σ 0 0 ∧ δ 1 0 = g*σ 1 0 := by
  let g := d.gcd (δ 1 0).natAbs
  have eq : Int.gcd (d:ℤ) (δ 1 0) = g := by simp [Int.gcd,g]
  have n : (g:ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left (δ 1 0).natAbs p).ne'
  obtain ⟨k,hk⟩ := (show (g:ℤ) ∣ (d:ℤ) by rw [← eq]; exact Int.gcd_dvd_left ..)
  obtain ⟨v,hv⟩ := (show (g:ℤ) ∣ δ 1 0 by rw [← eq]; exact Int.gcd_dvd_right ..)
  have kv : IsCoprime k v := by
    have a := Int.gcd_eq_gcd_ab (d:ℤ) (δ 1 0)
    rw [eq] at a
    refine ⟨Int.gcdA (d:ℤ) (δ 1 0),Int.gcdB (d:ℤ) (δ 1 0),mul_left_cancel₀ n ?_⟩
    linear_combination -a - Int.gcdA (d:ℤ) (δ 1 0)*hk - Int.gcdB (d:ℤ) (δ 1 0)*hv
  have av := (coprime_column δ).of_isCoprime_of_dvd_right
    (show v ∣ δ 1 0 from ⟨g,by rw [hv,mul_comm]⟩)
  obtain ⟨σ,a,b⟩ := primitive_column (kv.mul_left av)
  exact ⟨σ,by rw [a,hk,mul_assoc],by rw [b]; exact hv⟩

#print axioms split_column
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.Moonshine ModularForm

theorem triangle_scale {d : ℕ} (p : 0 < d) (δ : SL(2,ℤ)) :
    let g := d.gcd (δ 1 0).natAbs
    ∃ (σ : SL(2,ℤ)) (A : GL (Fin 2) ℝ), scaleGL d p * mapGL ℝ δ = mapGL ℝ σ * A ∧
      A.det.val = d ∧ A 1 0 = 0 ∧ A 0 0 = g ∧ A 1 1 = (d:ℝ)/g ∧
      (d:ℤ)*δ 0 0 = g*σ 0 0 ∧ δ 1 0 = g*σ 1 0 := by
  let g := d.gcd (δ 1 0).natAbs
  obtain ⟨σ,a,b⟩ := split_column d p δ
  let B := scaleGL d p * mapGL ℝ δ
  let D := mapGL ℝ σ
  let A := D⁻¹ * B
  have det : A.det.val = d := by
    unfold A D B
    rw [map_mul,Units.val_mul,map_inv,Units.val_inv_eq_inv_val,map_mul,Units.val_mul,
      det_val_mapGL,det_val_mapGL,scale_det,inv_one,one_mul,mul_one]
  have col (i) : B i 0 = (g:ℝ)*D i 0 := by
    unfold B D scaleGL
    fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · exact_mod_cast a
    · exact_mod_cast b
  have v (i : Fin 2) : A i 0 = (g:ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 := by
    have id : (D⁻¹).val * D.val = 1 := D.inv_val
    rw [← id,Matrix.mul_apply,mul_sum]
    change ((D⁻¹).val * B.val) i 0 = _
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [col,mul_left_comm]
  have x : A 0 0 = g := by simpa using v 0
  have y : A 1 0 = 0 := by simpa using v 1
  refine ⟨σ,A,(mul_inv_cancel_left D B).symm,det,y,x,?_,a,b⟩
  have n : (g:ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left (δ 1 0).natAbs p).ne'
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,x,y,mul_zero,sub_zero] at det
  exact (eq_div_iff n).mpr ((mul_comm _ _).trans det)

theorem triangle_delta (A : GL (Fin 2) ℝ) (p : 0 < A.det.val) (tri : A 1 0 = 0)
    {r : ℝ} (rate : r = A 0 0 / A 1 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Leading (fun z : ℍ => discriminant (A • z)) (-r) c := by
  let u := Complex.exp (2*π*Complex.I*((A 0 1:ℂ)/A 1 1))
  have n : A 1 1 ≠ 0 := fun h => by
    simp [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,tri,h] at p
  have e (z : ℍ) : qPar (A • z) = u * damp r z := by
    rw [qPar,Function.Periodic.qParam,coe_smul_of_det_pos p,num,denom,tri,rate,damp]
    unfold u
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have q := Complex.ofReal_ne_zero.mpr n
    simp only [zero_mul,zero_add]
    field_simp
    ring
  have t := (delta_jet.limit.comp (tendsto_smul_atImInfty tri)).const_mul u
  rw [mul_one] at t
  have nu : u ≠ 0 := Complex.exp_ne_zero _
  refine ⟨u,nu,t.congr' (Eventually.of_forall fun z => ?_)⟩
  simp only [Function.comp_apply,e,damp_neg]
  have q := damp_ne r z
  field_simp

theorem delta_order (d : ℕ) (p : 0 < d) (δ : SL(2,ℤ)) :
    ∃ c : ℂ, c ≠ 0 ∧ Leading
      (fun z : ℍ => discriminant (scaleGL d p • δ • z) / factor δ z ^ (12:ℤ))
      (-((d.gcd (δ 1 0).natAbs:ℝ)^2/d)) c := by
  obtain ⟨τ,A,eq,det,tri,a,b,_,_⟩ := triangle_scale p δ
  have pos : 0 < A.det.val := by rw [det]; exact_mod_cast p
  have n : A 1 1 ≠ 0 := fun h => by
    simp [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,tri,h] at pos
  have q := Complex.ofReal_ne_zero.mpr n
  obtain ⟨u,nu,t⟩ := triangle_delta A pos tri
    (r := (d.gcd (δ 1 0).natAbs:ℝ)^2/d) (by rw [a,b,div_div_eq_mul_div,sq])
  have e (z : ℍ) : factor δ z = factor τ (A • z) * (A 1 1:ℂ) := by
    have h := congrArg (fun B : GL (Fin 2) ℝ => denom B z) eq
    simp only [denom_cocycle_σ,UpperHalfPlane.σ,det_val_mapGL,ite_eq_left one_pos,
      ite_eq_left pos,ContinuousAlgEquiv.refl_apply] at h
    simpa [denom,scaleGL,tri,factor] using h
  have act (z : ℍ) : scaleGL d p • δ • z = τ • A • z := by
    change scaleGL d p • mapGL ℝ δ • z = mapGL ℝ τ • A • z
    rw [← mul_smul,eq,mul_smul]
  refine ⟨u / (A 1 1:ℂ)^12,div_ne_zero nu (pow_ne_zero _ q),?_⟩
  unfold Leading at t
  apply (t.div_const _).congr'
  refine Eventually.of_forall fun z => ?_
  simp only [act,discriminant_smul,e]
  change _ = _ * (factor τ (A • z) ^ (12:ℤ) * _ / _)
  have v := factor_ne τ (A • z)
  norm_num
  field_simp

theorem scaled_delta (d : ℕ) (p : 0 < d) (div : d ∣ N) :
    Realized N 12 (fun s => (d.gcd s:ℝ)^2/d) (if d = 1 then -24 else 0) := by
  refine ⟨fun z => discriminant (scaleGL d p • z),
    mdiff_Δ.comp (mdifferentiable_smul (by rw [scale_det]; exact_mod_cast p)),
    fun _ => discriminant_ne_zero _,?_,delta_order d p,?_⟩
  · intro δ m
    exact scale_level p δ (dvd_trans (Int.natCast_dvd_natCast.mpr div)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp m)))
  dsimp only
  rw [Nat.gcd_zero_right,sq,mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact scaled_jet p

#print axioms scaled_delta
end MonsterRoute.Modular
end
