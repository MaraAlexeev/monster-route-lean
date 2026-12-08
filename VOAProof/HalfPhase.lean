import LevelMoon
import CuspRates
import SimplePoles

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine AutMonster
open scoped ComplexConjugate

def reflect (z : ℍ) : ℍ := ⟨-conj (z:ℂ),by simpa using z.im_pos⟩

theorem reflect_q (z : ℍ) : qPar (reflect z) = conj (qPar z) := by
  unfold qPar Function.Periodic.qParam
  rw [← Complex.exp_conj]
  change Complex.exp (2*π*Complex.I*(-conj (z:ℂ))/1) = _
  simp [map_ofNat]

theorem reflect_moon (g : AutVnat) (z : ℍ) :
    mckayThompsonFun g (reflect z) = conj (mckayThompsonFun g z) := by
  unfold mckayThompsonFun
  rw [reflect_q,map_add,map_inv₀,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  obtain ⟨q,e⟩ := rationalTraces g n
  rw [e]
  simp

def reflected (δ : SL(2,ℤ)) : SL(2,ℤ) :=
  slOfDetOne (δ 0 0) (-δ 0 1) (-δ 1 0) (δ 1 1) (by
    rw [neg_mul_neg,← Matrix.det_fin_two]; exact δ.property)

theorem reflect_smul (δ : SL(2,ℤ)) (z : ℍ) :
    reflect (δ • z) = reflected δ • reflect z := by
  apply UpperHalfPlane.ext
  change -conj ((δ • z : ℍ):ℂ) = _
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  simp [reflected,slOfDetOne,reflect]
  ring

theorem real_cusp (g : AutVnat) (level : Gamma0 N ≤ fixes (mckayThompsonFun g))
    (δ : SL(2,ℤ)) (d : (N:ℤ) ∣ δ 1 0 * δ 1 1) (z : ℍ) :
    mckayThompsonFun g (δ • reflect z) = conj (mckayThompsonFun g (δ • z)) := by
  have mem : reflected δ * δ⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have eq : (reflected δ * δ⁻¹) 1 0 = -2 * (δ 1 0 * δ 1 1) := by
      change ((reflected δ).val * (δ⁻¹).val) 1 0 = _
      simp [reflected,slOfDetOne,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_right d _
  rw [← reflect_moon,reflect_smul]
  have e := level mem (δ • reflect z)
  simpa only [mul_smul,inv_smul_smul] using e.symm

#print axioms real_cusp
end MonsterRoute.Modular
end

/-! A pole gives an affine comparison with the expansion at infinity.
If reflection fixes the cusp function, the displacement is a half integer. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine AutMonster
open scoped ComplexConjugate _root_.Modular

def affine (a b : ℝ) (p : 0 < a) (z : ℍ) : ℍ :=
  ⟨a*(z:ℂ)+b,by simpa [Complex.mul_im] using mul_pos p z.im_pos⟩

theorem affine_pole (g : AutVnat) (δ : SL(2,ℤ)) {r : ℝ} (pos : 0 < r)
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r) :
    ∃ b : ℝ, ∀ z : ℍ, mckayThompsonFun g (δ • z) = mckayThompsonFun g (affine r b pos z) := by
  obtain ⟨Γ,M,G,H⟩ := M8.conwayNortonConjecture_holds g
  let D := mapGL ℝ δ
  let c := D • cuspInfty
  have dp : D.det.val = 1 := det_val_mapGL _
  by_cases e : ∃ γ ∈ Γ, γ • cuspInfty = c
  · obtain ⟨γ,hγ,t⟩ := e
    have inv := Γ.inv_mem hγ
    let A := γ⁻¹ * D
    have eq : A • cuspInfty = cuspInfty := by
      rw [show A = γ⁻¹ * D from rfl,mul_smul,show D • cuspInfty = γ • cuspInfty from t.symm,inv_smul_smul]
    have p : 0 < A.det.val := by
      unfold A
      rw [map_mul,Units.val_mul,G.2.1.det_eq inv,dp]; simp
    have zero := OnePoint.smul_infty_eq_self_iff.mp eq
    have T := (infinity_rate H).tri _ p zero
    have same (z : ℍ) : mckayThompsonFun g (A • z) = mckayThompsonFun g (δ • z) := by
      unfold A
      rw [mul_smul,H.invariant _ inv]
      rfl
    simp only [same,mul_one] at T
    have rate := h.unique T
    have d : A.det.val = A 0 0 * A 1 1 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,zero,mul_zero,sub_zero]
    have n : A 1 1 ≠ 0 := fun x => by simp [d,x] at p
    refine ⟨A 0 1 / A 1 1,fun z => ?_⟩
    rw [← same]
    congr 1
    apply UpperHalfPlane.ext
    change _ = (r:ℂ)*(z:ℂ)+((A 0 1 / A 1 1:ℝ):ℂ)
    rw [coe_smul_of_det_pos p,num,denom,zero,rate,d]
    push_cast
    have q := Complex.ofReal_ne_zero.mpr n
    simp only [zero_mul,zero_add]
    rw [show (A 0 0:ℂ) * (A 1 1:ℂ) / (A 1 1:ℂ)^2 = (A 0 0:ℂ) / (A 1 1:ℂ) by field_simp]
    field_simp
  have other : IsOtherCusp Γ c :=
    ⟨G.2.2.2.isCusp_iff.mpr (isCusp_SL2Z_iff'.mpr ⟨δ,rfl⟩),
      fun γ h eq => e ⟨γ,h,eq⟩⟩
  obtain ⟨v,hv⟩ := H.cuspFinite c other
  have lim : Tendsto (fun z : ℍ => mckayThompsonFun g (δ • z)) atImInfty (𝓝 v) :=
    hv D ⟨by rw [dp]; exact one_pos,rfl⟩
  exact False.elim (pos.ne' (h.unique (Rate.finite lim)))

theorem half_phase (g : AutVnat) (level : Gamma0 N ≤ fixes (mckayThompsonFun g))
    (δ : SL(2,ℤ)) (d : (N:ℤ) ∣ δ 1 0 * δ 1 1) {r : ℝ} (pos : 0 < r)
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r) :
    ∃ k : ℤ, ∀ z : ℍ, mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine r ((k:ℝ)/2) pos z) := by
  obtain ⟨b,hb⟩ := affine_pole g δ pos h
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
  let L := affine 1 (2*b) one_pos
  have per (z : ℍ) : mckayThompsonFun g (L z) = mckayThompsonFun g z + 0 := by
    let y := reflect (affine r⁻¹ (b/r) (inv_pos.mpr pos) z)
    have a : affine r b pos (reflect y) = L z := by
      apply UpperHalfPlane.ext
      simp [affine,L,reflect,y]
      have n := Complex.ofReal_ne_zero.mpr pos.ne'
      field_simp
      ring
    have c : affine r b pos y = reflect z := by
      apply UpperHalfPlane.ext
      simp [affine,reflect,y]
      have n := Complex.ofReal_ne_zero.mpr pos.ne'
      field_simp
      ring
    rw [← a,← hb,real_cusp g level δ d,hb,c,reflect_moon,starRingEnd_self_apply,add_zero]
  have q (z : ℍ) : (L z:ℂ) = ((1:ℝ):ℂ)*z+((2*b:ℝ):ℂ) := rfl
  obtain ⟨_,⟨k,e⟩,_⟩ := affine_eq_of_normalized H.normalized H.normalized one_pos q per
  exact ⟨k,by rw [show (k:ℝ)/2 = b by linarith]; exact hb⟩

#print axioms half_phase
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical

def standard (s w : ℕ) (δ : SL(2,ℤ)) : Prop :=
  δ 1 0 = s ∧ (w:ℤ) ∣ δ 1 1

theorem standard_exists {s w : ℕ} (cop : Nat.Coprime s w) :
    ∃ δ, standard s w δ := by
  have sw : IsCoprime (s:ℤ) (w:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact cop
  obtain ⟨x,y,h⟩ := sw
  exact ⟨slOfDetOne y (-x) s w (by linear_combination h),rfl,dvd_refl _⟩

theorem match_rate {f : ℍ → ℂ} {s w : ℕ} (level : Gamma0 (s*w) ≤ fixes f)
    (cop : Nat.Coprime s w) (δ σ : SL(2,ℤ)) (a : δ 1 0 = s) (b : σ 1 0 = s)
    {r : ℝ} (h : Rate (fun z : ℍ => f (δ • z)) r) :
    Rate (fun z : ℍ => f (σ • z)) r := by
  obtain ⟨t,e⟩ := exact_match cop δ σ a b
  let U := mapGL ℝ (upperSL t)
  have one : U.det.val = 1 := det_val_mapGL _
  have tri : U 1 0 = 0 := by simp [U,upperSL]
  have v : U 1 1 = 1 := by simp [U,upperSL]
  have q := h.tri U (by rw [one]; exact one_pos) tri
  rw [one,v,one_pow,div_one,one_mul] at q
  have eq (z : ℍ) : f (δ • U • z) = f (σ • z) := by
    change f (δ • upperSL t • z) = _
    have x := level e (σ • z)
    simpa only [mul_smul,inv_smul_smul] using x
  simpa only [eq] using q

theorem standard_phase (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (δ : SL(2,ℤ)) {s w : ℕ} (ps : 0 < s) (pw : 0 < w) (ord : orderOf g = s*w)
    (den : δ 1 0 = s) {r : ℝ} (pos : 0 < r)
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r)
    (σ : SL(2,ℤ)) (st : standard s w σ) :
    ∃ k : ℤ, ∀ z : ℍ, mckayThompsonFun g (σ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ ((k:ℝ)/2) (by positivity) z) := by
  obtain ⟨cop,e⟩ := exact_pole g move bad δ s w ps pw ord den h pos
  have lev := zero_level g (M8.autVnat_isOfFinOrder g).orderOf_pos move bad
  rw [ord] at lev
  have t := match_rate lev cop δ σ den st.1 h
  have rw' : r = (w:ℝ)⁻¹ := by
    have n : (w:ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ n (e.trans (mul_inv_cancel₀ n).symm)
  subst r
  apply half_phase g lev σ _ _ t
  rw [st.1,Nat.cast_mul]
  exact mul_dvd_mul_left _ st.2

#print axioms standard_phase
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical
set_option maxHeartbeats 2500000

def returnMatrix (δ : SL(2,ℤ)) (w : ℕ) (pw : 0 < w) (k : ℤ) : GL (Fin 2) ℝ :=
  glUpperTri (w:ℝ)⁻¹ ((k:ℝ)/2) 1 (by positivity) * (mapGL ℝ δ)⁻¹

theorem return_det (δ : SL(2,ℤ)) (w : ℕ) (pw : 0 < w) (k : ℤ) :
    (returnMatrix δ w pw k).det.val = (w:ℝ)⁻¹ := by
  rw [returnMatrix,map_mul,Units.val_mul,map_inv,Units.val_inv_eq_inv_val,det_val_mapGL,
    inv_one,mul_one,Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,glUpperTri_val]
  simp

theorem return_fix (g : AutVnat) (δ : SL(2,ℤ)) (w : ℕ) (pw : 0 < w) (k : ℤ)
    (phase : ∀ z : ℍ, mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ ((k:ℝ)/2) (by positivity) z)) (z : ℍ) :
    mckayThompsonFun g (returnMatrix δ w pw k • z) = mckayThompsonFun g z := by
  let L := glUpperTri (w:ℝ)⁻¹ ((k:ℝ)/2) 1 (by positivity)
  have e (t : ℍ) : L • t = affine (w:ℝ)⁻¹ ((k:ℝ)/2) (by positivity) t := by
    apply UpperHalfPlane.ext
    unfold L
    rw [coe_glUpperTri_smul _ (by positivity)]
    simp [affine]
  change mckayThompsonFun g ((L * (mapGL ℝ δ)⁻¹) • z) = _
  rw [mul_smul,e,← phase]
  change mckayThompsonFun g (mapGL ℝ δ • (mapGL ℝ δ)⁻¹ • z) = _
  rw [smul_inv_smul]

theorem inverse_rate (g : AutVnat) (δ : SL(2,ℤ)) {s w : ℕ} (pw : 0 < w)
    (a : δ 1 0 = s) (b : δ 1 1 = w) (k : ℤ)
    (phase : ∀ z : ℍ, mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ ((k:ℝ)/2) (by positivity) z))
    (x : ℤ) (y : ℕ) (cop : IsCoprime x (y:ℤ)) (t : ℝ)
    (top : 1 - (k:ℝ)*s/2 = t*x) (bot : -(s:ℝ) = t*y) :
    ∃ (σ : SL(2,ℤ)) (r : ℝ), σ 1 0 = y ∧
      Rate (fun z : ℍ => mckayThompsonFun g (σ • z)) r ∧ t^2*w*r = 1 := by
  obtain ⟨σ,u,v⟩ := primitive_column cop
  obtain ⟨r,h⟩ := moon_rate g σ
  let B := returnMatrix δ w pw k
  have det : B.det.val = (w:ℝ)⁻¹ := return_det _ _ _ _
  have col (i) : B i 0 = t * (mapGL ℝ σ) i 0 := by
    unfold B returnMatrix
    rw [← map_inv]
    change ((glUpperTri (w:ℝ)⁻¹ ((k:ℝ)/2) 1 (by positivity)).val * (mapGL ℝ δ⁻¹).val) i 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,glUpperTri_val]
    have d (j) : (mapGL ℝ δ⁻¹) j 0 = (((δ⁻¹) j 0:ℤ):ℝ) := rfl
    rw [d,d]
    change _ = t * ((σ i 0:ℤ):ℝ)
    have nw : (w:ℝ) ≠ 0 := by positivity
    fin_cases i
    · simp [Matrix.adjugate_fin_two,u,b,a,nw]
      linarith
    · simpa [Matrix.adjugate_fin_two,v,a] using bot
  have q := column_rate σ h B (by rw [det]; positivity) t col
  have eq := return_fix g δ w pw k phase
  unfold B at q
  simp only [eq,return_det,div_inv_eq_mul] at q
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
  exact ⟨σ,r,v,h,q.unique (infinity_rate H)⟩

#print axioms inverse_rate
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical

/-- In a standard representative with lower row (s,w), an odd half
shift forces 4 to divide s. Invert the symmetry and apply the rate
theorems at the resulting primitive column. -/
theorem four_dvd (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    {s w : ℕ} (ps : 0 < s) (pw : 0 < w) (ord : orderOf g = s*w)
    (δ : SL(2,ℤ)) (a : δ 1 0 = s) (b : δ 1 1 = w) (k : ℤ) (odd : Odd k)
    (phase : ∀ z : ℍ, mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ ((k:ℝ)/2) (by positivity) z)) :
    4 ∣ s := by
  have sp : (0:ℝ) < s := by positivity
  by_cases even : 2 ∣ s
  · obtain ⟨t,st⟩ := even
    have pt : 0 < t := by omega
    by_contra no
    have ot : Odd (t:ℤ) := ⟨(t:ℤ)/2,by omega⟩
    obtain ⟨x,e⟩ := odd.mul ot
    have cop : IsCoprime x (t:ℤ) := ⟨-2,k,by linear_combination e⟩
    obtain ⟨σ,r,d,h,q⟩ := inverse_rate g δ pw a b k phase x t cop (-2)
      (by
        have er : (k:ℝ)*t = 2*x+1 := by exact_mod_cast e
        rw [st]; push_cast; linear_combination -er) (by rw [st]; push_cast; ring)
    have p : 0 < r := pos_of_mul_pos_right (show 0 < (-2:ℝ)^2*w*r by rw [q]; norm_num)
      (by positivity)
    have o : orderOf g = t*(2*w) := by rw [ord,st]; ring
    have z := (exact_pole g move bad σ t (2*w) pt (by positivity) o d h p).2
    push_cast at z
    linarith
  have os : Odd (s:ℤ) := ⟨(s:ℤ)/2,by omega⟩
  obtain ⟨y,e⟩ := odd.mul os
  let x := k*(s:ℤ)-2
  have two : IsCoprime x 2 := ⟨1,1-y,by unfold x; linear_combination e⟩
  have xs : IsCoprime x (s:ℤ) := by
    obtain ⟨u,v,uv⟩ := two
    exact ⟨u-v,v*k,by unfold x at *; linear_combination uv⟩
  have cop : IsCoprime x ((2*s:ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]; exact two.mul_right xs
  obtain ⟨σ,r,d,h,q⟩ := inverse_rate g δ pw a b k phase x (2*s) cop (-1/2)
    (by unfold x; push_cast; ring) (by push_cast; ring)
  have z := every_pole g move 1 σ (by positivity : 0 < 2*s) d
    (by simpa only [pow_one] using h : Rate (fun z : ℍ => mckayThompsonFun (g^1) (σ • z)) r)
  rw [pow_one,ord] at z
  push_cast at z
  nlinarith [congrArg (fun v : ℝ => (s:ℝ)*v) q]

#print axioms four_dvd
end MonsterRoute.Modular
end
