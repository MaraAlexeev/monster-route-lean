import PoleRates
import VOA.Moonshine.MoonshineCNGammaZeroCosets

/-! Exponential rates at arbitrary rational cusps. A change of upper
triangular coordinate rescales the rate and rotates the coefficient. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine
open scoped _root_.Modular

structure Rate (f : ℍ → ℂ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  term : ∃ c, Leading f r c ∧ (0 < r → c ≠ 0)

variable {f : ℍ → ℂ} {r s : ℝ} {Γ : Subgroup (GL (Fin 2) ℝ)}

theorem Rate.unique (a : Rate f r) (b : Rate f s) : r = s := by
  obtain ⟨c,h,n⟩ := a.term
  obtain ⟨d,k,m⟩ := b.term
  rcases lt_trichotomy r s with t|t|t
  · exact False.elim (m (a.nonneg.trans_lt t) (tendsto_nhds_unique k (h.slower t)))
  · exact t
  · exact False.elim (n (b.nonneg.trans_lt t) (tendsto_nhds_unique h (k.slower t)))

theorem Rate.slower (a : Rate f r) (lt : r < s) : Leading f s 0 := by
  obtain ⟨_,h,_⟩ := a.term
  exact h.slower lt

theorem Rate.finite {c : ℂ} (h : Tendsto f atImInfty (𝓝 c)) : Rate f 0 := by
  exact ⟨le_rfl,c,by simpa [Leading,damp] using h,by simp⟩

theorem infinity_rate (H : IsNormalizedHauptmodul Γ f) : Rate f 1 := by
  refine ⟨zero_le_one,1,?_,fun _ => one_ne_zero⟩
  have h := ((damp_zero one_pos).mul H.normalized).add (tendsto_const_nhds (x := (1:ℂ)))
  rw [zero_mul,zero_add] at h
  apply h.congr' (Eventually.of_forall fun z => ?_)
  have e : qPar z = damp 1 z := by simp [qPar,Function.Periodic.qParam,damp]
  change damp 1 z * (f z - (qPar z)⁻¹) + 1 = damp 1 z * f z
  rw [e,mul_sub,mul_inv_cancel₀ (show damp 1 z ≠ 0 from Complex.exp_ne_zero _),sub_add_cancel]

theorem Rate.affine (h : Rate f r) (A : GL (Fin 2) ℝ) (tri : A 1 0 = 0)
    {a b : ℝ} (pos : 0 < a)
    (eq : ∀ z : ℍ, ((A • z : ℍ) : ℂ) = a * (z:ℂ) + b) :
    Rate (fun z => f (A • z)) (a*r) := by
  obtain ⟨c,hc,n⟩ := h.term
  let u := Complex.exp (2*π*Complex.I*r*b)
  have ne : u ≠ 0 := Complex.exp_ne_zero _
  refine ⟨mul_nonneg pos.le h.nonneg,u⁻¹*c,?_,fun p =>
    mul_ne_zero (inv_ne_zero ne) (n (pos_of_mul_pos_right p pos.le))⟩
  unfold Leading at hc
  apply ((hc.comp (tendsto_smul_atImInfty tri)).const_mul (u⁻¹)).congr'
  refine Eventually.of_forall fun z => ?_
  have e : damp r (A • z) = u * damp (a*r) z := by
    unfold damp u
    rw [eq,← Complex.exp_add,Complex.ofReal_mul]
    congr 1
    ring
  change u⁻¹ * (damp r (A • z) * f (A • z)) = _
  rw [e,mul_assoc,inv_mul_cancel_left₀ ne]

theorem Rate.tri (h : Rate f r) (A : GL (Fin 2) ℝ) (pos : 0 < A.det.val)
    (zero : A 1 0 = 0) : Rate (fun z => f (A • z)) (A.det.val / (A 1 1)^2 * r) := by
  have d : A.det.val = A 0 0 * A 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,zero,mul_zero,sub_zero]
  have n : A 1 1 ≠ 0 := fun e => by simp [d,e] at pos
  apply h.affine A zero (b := A 0 1 / A 1 1) (div_pos pos (sq_pos_of_ne_zero n))
  intro z
  rw [coe_smul_of_det_pos pos,num,denom,zero,d]
  push_cast
  have q := Complex.ofReal_ne_zero.mpr n
  simp only [zero_mul,zero_add]
  rw [show (A 0 0:ℂ) * (A 1 1:ℂ) / (A 1 1:ℂ)^2 = (A 0 0:ℂ) / (A 1 1:ℂ) by field_simp]
  field_simp

theorem cusp_rate (G : IsMoonshineGroup Γ M) (H : IsNormalizedHauptmodul Γ f)
    (δ : SL(2,ℤ)) : ∃ r, Rate (fun z : ℍ => f (δ • z)) r := by
  let D := mapGL ℝ δ
  let c := D • cuspInfty
  have dp : D.det.val = 1 := det_val_mapGL _
  by_cases e : ∃ γ ∈ Γ, γ • cuspInfty = c
  · obtain ⟨γ,h,t⟩ := e
    have inv := Γ.inv_mem h
    have eq : (γ⁻¹ * D) • cuspInfty = cuspInfty := by
      rw [mul_smul,show D • cuspInfty = γ • cuspInfty from t.symm,inv_smul_smul]
    have pos : 0 < (γ⁻¹ * D).det.val := by
      rw [map_mul,Units.val_mul,G.2.1.det_eq inv,dp]; simp
    have T := (infinity_rate H).tri _ pos (OnePoint.smul_infty_eq_self_iff.mp eq)
    simp only [mul_smul,H.invariant _ inv] at T
    exact ⟨_,T⟩
  have other : IsOtherCusp Γ c :=
    ⟨G.2.2.2.isCusp_iff.mpr (isCusp_SL2Z_iff'.mpr ⟨δ,rfl⟩),
      fun γ h eq => e ⟨γ,h,eq⟩⟩
  obtain ⟨v,hv⟩ := H.cuspFinite c other
  exact ⟨0,Rate.finite (hv D ⟨by rw [dp]; exact one_pos,rfl⟩)⟩

#print axioms cusp_rate
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine

/-- It suffices to bound one rate per right coset of the congruence subgroup. -/
theorem bounded_cusps {Γ : Subgroup (GL (Fin 2) ℝ)} {f : ℍ → ℂ}
    (G : IsMoonshineGroup Γ M) (H : IsNormalizedHauptmodul Γ f) :
    ∃ B : ℝ, ∀ (δ : SL(2,ℤ)) (r : ℝ), Rate (fun z : ℍ => f (δ • z)) r → r ≤ B := by
  classical
  let _ : NeZero M := ⟨G.1.ne'⟩
  let Q := SL(2,ℤ) ⧸ Gamma0 M
  let rep (x : Q) : SL(2,ℤ) := (Quotient.out x)⁻¹
  choose rate hr using fun x : Q => cusp_rate G H (rep x)
  obtain ⟨B,hB⟩ := (Set.finite_range rate).bddAbove
  refine ⟨B,fun δ r h => ?_⟩
  let x : Q := (δ⁻¹ : SL(2,ℤ))
  have e : ((rep x)⁻¹ : SL(2,ℤ)) = Quotient.out x := inv_inv _
  have eq : (((rep x)⁻¹ : SL(2,ℤ)) : Q) = (δ⁻¹ : SL(2,ℤ)) := by
    rw [e]
    exact Quotient.out_eq x
  have mem : rep x * δ⁻¹ ∈ Gamma0 M := by
    simpa only [inv_inv] using (QuotientGroup.eq.mp eq)
  have id : (fun z : ℍ => f (rep x • z)) = fun z => f (δ • z) := by
    funext z
    have a := H.invariant _ (G.2.2.1 ⟨_,mem,rfl⟩) (δ • z)
    change f ((rep x * δ⁻¹) • δ • z) = _ at a
    simpa only [mul_smul,inv_smul_smul] using a
  have k := hr x
  rw [id] at k
  rw [h.unique k]
  exact hB ⟨x,rfl⟩

#print axioms bounded_cusps
end MonsterRoute.Modular
end

/-! Factoring a change of cusp. Removing a primitive first column leaves
an upper triangular matrix. The square of the common factor divided by
the determinant is exactly the change in the exponential rate. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

variable {f : ℍ → ℂ} {r : ℝ}

theorem column_rate (δ : SL(2,ℤ)) (h : Rate (fun z : ℍ => f (δ • z)) r)
    (B : GL (Fin 2) ℝ) (d : 0 < B.det.val) (k : ℝ)
    (col : ∀ i, B i 0 = k * (mapGL ℝ δ) i 0) :
    Rate (fun z : ℍ => f (B • z)) (k^2/B.det.val*r) := by
  let D := mapGL ℝ δ
  let A := D⁻¹ * B
  have t : A.det.val = B.det.val := by
    simp only [A,map_mul,map_inv,Units.val_mul,Units.val_inv_eq_inv_val,D,det_val_mapGL,
      inv_one,one_mul]
  have v (i : Fin 2) : A i 0 = k * (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 := by
    have id : (D⁻¹).val * D.val = 1 := D.inv_val
    rw [← id,Matrix.mul_apply,mul_sum]
    change ((D⁻¹).val * B.val) i 0 = _
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [col,mul_left_comm]
  have a : A 0 0 = k := by simpa using v 0
  have c : A 1 0 = 0 := by simpa using v 1
  have e : A.det.val = k * A 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,a,c,mul_zero,sub_zero]
  have p : 0 < A.det.val := t.symm ▸ d
  have n : A 1 1 ≠ 0 := fun x => by simp [e,x] at p
  have scale : A.det.val / (A 1 1)^2 = k^2/B.det.val := by
    apply (div_eq_div_iff (pow_ne_zero _ n) d.ne').mpr
    rw [← t,e]
    ring
  have u := h.tri A p c
  rw [scale] at u
  change Rate (fun z : ℍ => f (D • A • z)) _ at u
  simpa only [A,mul_smul,smul_inv_smul] using u

theorem primitive_column {a c : ℤ} (ac : IsCoprime a c) :
    ∃ δ : SL(2,ℤ), δ 0 0 = a ∧ δ 1 0 = c := by
  obtain ⟨u,v,h⟩ := ac
  exact ⟨slOfDetOne a (-v) c u (by linear_combination h),rfl,rfl⟩

theorem coprime_column (δ : SL(2,ℤ)) : IsCoprime (δ 0 0) (δ 1 0) :=
  ⟨δ 1 1,-δ 0 1,by rw [mul_comm (δ 1 1),neg_mul,← sub_eq_add_neg,← Matrix.det_fin_two]; exact δ.property⟩

#print axioms column_rate
end MonsterRoute.Modular
end
