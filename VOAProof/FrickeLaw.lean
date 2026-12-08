import NoZero

/-! Determine the growth at zero itself. The finite alternative gives a current,
and in the pole alternative the logarithmic derivative determines the exact rate. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical Heat Heat.Twining Fractional
open scoped _root_.Modular
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem fricke_rate {g : Aut VnatVOA} (move : has_move g)
    (quiet : ¬ reads_current g (orderOf g)) :
    Rate (fun z : ℍ => mckayThompsonFun g (ModularGroup.S • z)) (orderOf g:ℝ)⁻¹ := by
  have pg := (M8.autVnat_isOfFinOrder g).orderOf_pos
  obtain ⟨s,_⟩ := first_sample (Y := move.choose) move.choose_spec.2.choose_spec
  have weight := fricke_weight move quiet s
  obtain ⟨Γ,M,pos,detΓ,inc,comm,H⟩ := conwayNortonGammaOne_holds g
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pg,pow_orderOf_eq_one g⟩)
  obtain ⟨r,h⟩ := moon_rate g ModularGroup.S
  let D := mapGL ℝ ModularGroup.S
  let c := D • cuspInfty
  have dp : D.det.val = 1 := det_val_mapGL _
  by_cases e : ∃ γ ∈ Γ, γ • cuspInfty = c
  · obtain ⟨γ,hγ,t⟩ := e
    have inv := Γ.inv_mem hγ
    have eq : (γ⁻¹ * D) • cuspInfty = cuspInfty := by
      rw [mul_smul,show D • cuspInfty = γ • cuspInfty from t.symm,inv_smul_smul]
    have pos : (γ⁻¹ * D).det.val = 1 := by
      rw [map_mul,Units.val_mul,detΓ.det_eq inv,dp]; simp
    have z := OnePoint.smul_infty_eq_self_iff.mp eq
    have T := (infinity_rate H).tri _ (show 0 < (γ⁻¹ * D).det.val by rw [pos]; exact one_pos) z
    have a : D 0 0 = 0 := by change ((0:ℤ):ℝ) = 0; norm_num
    have b : D 1 0 = 1 := by change ((1:ℤ):ℝ) = 1; norm_num
    have v : D 0 1 = -1 := by change ((-1:ℤ):ℝ) = -1; norm_num
    have w : D 1 1 = 0 := a
    have zero : (γ⁻¹) 1 1 = 0 := by
      change ((γ⁻¹).val * D.val) 1 0 = 0 at z
      simpa only [Matrix.mul_apply,Fin.sum_univ_two,a,b,mul_zero,zero_add,mul_one] using z
    have neg : (γ⁻¹ * D) 1 1 = -(γ⁻¹) 1 0 := by
      change ((γ⁻¹).val * D.val) 1 1 = _
      simp [Matrix.mul_apply,Fin.sum_univ_two,v,w]
    have det : (γ⁻¹).det.val = 1 := by rw [detΓ.det_eq inv]; rfl
    obtain ⟨f,x,ex,l⟩ := pole_expansion_at (insertMoon g pg) (by simp [inserted_series])
      _ (show 0 < (γ⁻¹).det.val by rw [det]; exact one_pos) zero
      (by rw [inserted_function]; exact H.invariant _ inv)
    rw [pos,neg,neg_sq,mul_one] at T
    simp only [mul_smul,H.invariant _ inv] at T
    rw [det] at ex
    have er : r = x := (h.unique T).trans ex.symm
    have eq := expansion_weight s pg (pow_orderOf_eq_one g) moon_good.2.1 moon_good.2.2 moon_charge l
    have re : r = (orderOf g:ℝ)⁻¹ := by
      rw [er]
      apply Complex.ofReal_injective
      push_cast
      rw [one_div] at weight
      linear_combination eq - weight
    rwa [← re]
  have other : IsOtherCusp Γ c :=
    ⟨comm.isCusp_iff.mpr (isCusp_SL2Z_iff'.mpr ⟨ModularGroup.S,rfl⟩),
      fun γ h eq => e ⟨γ,h,eq⟩⟩
  obtain ⟨v,hv⟩ := H.cuspFinite c other
  have lim : Tendsto (at_zero (insertMoon g pg)) atImInfty (𝓝 v) := by
    unfold at_zero; rw [inserted_function]; exact hv D ⟨by rw [dp]; exact one_pos,rfl⟩
  have val : valueAtInfty (at_zero (insertMoon g pg)) ≠ 0 := by
    rw [valueAtInfty,lim.limUnder_eq]
    intro eq
    apply no_zero g move
    unfold at_zero at lim
    rw [inserted_function,eq] at lim
    exact lim
  have per := periodic_comp_smul_ofComplex (f := mckayThompsonFun g) (δ := D) (h := M)
    (H.invariant _ (conj_glUpperUnipotent_mem_of_gamma1GL_le inc ModularGroup.S))
  obtain ⟨f,w⟩ := regular_expansion (insertMoon g pg) (Nat.cast_pos.mpr pos)
    (by unfold at_zero; rw [inserted_function]; exact per)
    (by unfold at_zero; rw [inserted_function]; exact H.holomorphic.comp (mdifferentiable_smul (show 0 < D.det.val by rw [dp]; exact one_pos)))
    (lim.isBigO_one ℝ) val
  have eq := expansion_weight s pg (pow_orderOf_eq_one g) moon_good.2.1 moon_good.2.2 moon_charge w
  have ne : (1:ℂ)/orderOf g ≠ 0 := by exact div_ne_zero one_ne_zero (by exact_mod_cast pg.ne')
  push_cast at eq
  exact False.elim (ne (by linear_combination weight - eq))

#print axioms fricke_rate
end MonsterRoute.Modular
end

/-! Reality permits a half-period ambiguity. An odd half-period would
give a pole at denominator two growing twice as fast as replication allows. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical Heat Heat.Twining Fractional
open scoped _root_.Modular
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem moon_some_level (g : AutVnat) : ∃ M, Gamma0 M ≤ fixes (mckayThompsonFun g) := by
  obtain ⟨Γ,M,⟨_,_,inc,_⟩,H⟩ := M8.conwayNortonConjecture_holds g
  exact ⟨M,fun γ h => H.invariant (mapGL ℝ γ) (inc ⟨γ,h,rfl⟩)⟩

theorem translate_moon (g : AutVnat) (j : ℤ) (z : ℍ) :
    mckayThompsonFun g (upperSL j • z) = mckayThompsonFun g z := by
  obtain ⟨M,lev⟩ := moon_some_level g
  exact lev (show upperSL j ∈ Gamma0 M by rw [Gamma0_mem]; simp [upperSL]) z

theorem fricke_symmetry {g : Aut VnatVOA} (move : has_move g)
    (quiet : ¬ reads_current g (orderOf g)) (z : ℍ) :
    mckayThompsonFun g (ModularGroup.S • z) =
      mckayThompsonFun g (affine (orderOf g:ℝ)⁻¹ 0
        (inv_pos.mpr (Nat.cast_pos.mpr (M8.autVnat_isOfFinOrder g).orderOf_pos)) z) := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  have nz : (orderOf g:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  obtain ⟨M,lev⟩ := moon_some_level g
  obtain ⟨k,eq⟩ := half_phase g lev ModularGroup.S (by simp [ModularGroup.S])
    (by positivity : 0 < (orderOf g:ℝ)⁻¹) (fricke_rate move quiet)
  have even : 2 ∣ k := by
    by_contra n
    let δ := ModularGroup.S * upperSL (orderOf g)
    have a : δ 1 0 = (1:ℕ) := by
      change (ModularGroup.S.val * (upperSL _).val) 1 0 = _
      simp [Matrix.mul_apply,Fin.sum_univ_two,ModularGroup.S,upperSL,slOfDetOne]
    have b : δ 1 1 = (orderOf g:ℤ) := by
      change (ModularGroup.S.val * (upperSL _).val) 1 1 = _
      simp [Matrix.mul_apply,Fin.sum_univ_two,ModularGroup.S,upperSL,slOfDetOne]
    have ph (y : ℍ) : mckayThompsonFun g (δ • y) =
        mckayThompsonFun g (affine (orderOf g:ℝ)⁻¹ (((k+2:ℤ):ℝ)/2) (by positivity) y) := by
      unfold δ
      rw [mul_smul,eq]
      congr 1
      apply UpperHalfPlane.ext
      change ((orderOf g:ℝ)⁻¹:ℝ) * ((upperSL (orderOf g) • y : ℍ):ℂ) + ((k:ℝ)/2:ℝ) = _
      rw [coe_specialLinearGroup_apply]
      simp [affine,upperSL,slOfDetOne]
      field_simp
      ring
    have cop : IsCoprime k ((2:ℕ):ℤ) := ⟨1,-(k/2),by push_cast; omega⟩
    obtain ⟨σ,r,d,h,q⟩ := inverse_rate g δ pn a b (k+2) ph k 2 cop (-1/2)
      (by push_cast; ring) (by norm_num)
    have u := every_pole g move 1 σ (by decide : 0 < 2) d
      (by simpa only [pow_one] using h : Rate (fun z : ℍ => mckayThompsonFun (g^1) (σ • z)) r)
    rw [pow_one] at u
    push_cast at u
    linarith
  obtain ⟨j,rfl⟩ := even
  rw [eq,← translate_moon g j (affine _ 0 _ z)]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp [affine,upperSL,slOfDetOne]

#print axioms fricke_symmetry
end MonsterRoute.Modular
end

/-! The whole normalized twisted character is now determined. Each level
dimension is the corresponding ordinary trace times the ground dimension. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical Heat Heat.Twining Fractional
open scoped _root_.Modular
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open PowerSeries Module Offset Periods

/-- The classical Fricke functional equation at the actual order of g,
written with S on the left to keep the scaling explicit. -/
def fricke (g : Aut VnatVOA) : Prop :=
  ∀ z : ℍ, mckayThompsonFun g (ModularGroup.S • z) =
    mckayThompsonFun g (affine (orderOf g:ℝ)⁻¹ 0
      (inv_pos.mpr (Nat.cast_pos.mpr (M8.autVnat_isOfFinOrder g).orderOf_pos)) z)

theorem fricke_expansion {g : Aut VnatVOA} (F : fricke g) (pn : 0 < orderOf g) :
    expansion (insertMoon g pn) (insertMoon g pn) ((1:ℝ)/orderOf g) ((1:ℝ)/orderOf g) := by
  refine ⟨by positivity,by simp [inserted_series],?_⟩
  intro x hx
  have eq : ModularGroup.S • upper (dual x) (dual_pos hx) = upper x hx := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul]
    change (-point (dual x))⁻¹ = point x
    exact inv_eq_of_mul_eq_one_right (by rw [neg_mul,mul_comm,dual_points hx,neg_neg])
  rw [axis_value _ hx,inserted_function,← eq,F,← inserted_function g pn]
  rw [laurent]
  have q := affine_param (by positivity : 0 < (1:ℝ)/orderOf g) (dual_pos hx) (b := 0)
  rw [one_div] at q ⊢
  simp only [Complex.ofReal_zero,add_zero,mul_zero,Complex.exp_zero,one_mul] at q
  simp only [affine,Complex.ofReal_zero,add_zero]
  rw [show ((upper (dual x) (dual_pos hx)):ℂ) = Periods.point (dual x) from rfl,q]
  simp only [nome,Nat.cast_one,div_one,Real.exp_neg,Complex.ofReal_inv,div_inv_eq_mul]
  ring

/-- Index zero means the ground space. Index j is j/N units above it.
The right side uses the trace on ordinary Moonshine weight j. -/
theorem fricke_dimensions {g : Aut VnatVOA} (F : fricke g) (s : Sample g (orderOf g))
    (j : ℕ) :
    (finrank ℂ (piece s j) : ℂ) =
      (finrank ℂ (piece s 0) : ℂ) * PowerSeries.coeff j (1 + X * mckayThompson g) := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  obtain ⟨v,z,t,h,lev,_,rep⟩ := stretched_at pn one_pos
    (show expansion (insertMoon g pn) (insertMoon g pn) (1/(orderOf g:ℝ))
      (((1:ℕ):ℝ)/orderOf g) by simpa only [Nat.cast_one] using fricke_expansion F pn)
  obtain ⟨_,k⟩ := character_comparison s pn (pow_orderOf_eq_one g) moon_good.2.1
    moon_good.2.2 moon_charge h lev rep
  have d := k j
  have vj (i : ℕ) : PowerSeries.coeff i v.val = PowerSeries.coeff i (1 + X * mckayThompson g) := by
    rw [t,thin,coeff_mk,ite_eq_left (one_dvd _),Nat.div_one,inserted_series]
  have ne : PowerSeries.coeff 0 (Z s VnatVOA.vacuum) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact vacuum_unit s
  have one : PowerSeries.coeff 0 (1 + X * mckayThompson g) = 1 := by simp
  rw [vj,vj,one,one_div] at d
  have bot := vacuum_level s 0
  rw [Nat.cast_zero] at bot
  rw [← vacuum_level s j,← bot,d,← mul_assoc,mul_inv_cancel₀ ne,one_mul]

#print axioms fricke_dimensions
end MonsterRoute.Modular
end

/-! Deciding whether a Moonshine move returns to Leech now needs only
an ordinary modular function. No reverse orbifold theorem is assumed. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical Heat Heat.Twining Fractional
open scoped _root_.Modular
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open PowerSeries Products Involutions Quartic

theorem no_current_of_fricke {g : Aut VnatVOA} (F : fricke g)
    (s : Sample g (orderOf g)) : ¬ reads_current g (orderOf g) := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  have per := pow_orderOf_eq_one g
  have w := expansion_weight s pn per moon_good.2.1 moon_good.2.2 moon_charge
    (fricke_expansion F pn)
  push_cast at w
  rintro ⟨h,t,m,a,e,nz,u⟩
  rw [correct s per t,w] at e
  have eq : m = 1 := by
    have ne : (orderOf g:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    have z : (m:ℂ)/orderOf g = 1/orderOf g := by linear_combination e
    exact_mod_cast (div_left_inj' ne).mp z
  subst m
  have p := (positive_reading s pn per moon_good.2.1 moon_good.2.2 1).mp ⟨a,nz,u⟩
  rw [occupied_iff,vacuum_level,fricke_dimensions F] at p
  have zero := mckayThompson_coeff_zero g
  rw [map_add,coeff_one,show (1:ℕ) = 0+1 from rfl,coeff_succ_X_mul,zero] at p
  simp at p

theorem fricke_iff {g : Aut VnatVOA} (move : has_move g) :
    fricke g ↔ ¬ reads_current g (orderOf g) := by
  refine ⟨fun F => ?_,fricke_symmetry move⟩
  obtain ⟨Y,_,e,cy⟩ := move
  obtain ⟨s,_⟩ := first_sample (Y := Y) cy
  exact no_current_of_fricke F s

theorem leech_iff_nonfricke {Y : Obj} {g : Aut VnatVOA} {e : ExtendsFixed g Y.V}
    (hy : Good Y) (cy : Cyclic N e) : point Y = leechPoint ↔ ¬ fricke g := by
  have ord := cy.2.1
  subst N
  rw [returns_iff hy cy,fricke_iff ⟨Y,hy,e,cy⟩,not_not]

theorem full_of_fricke_products {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications)
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      fricke g → ∃ s : Sample g (orderOf g), products_available s) : Goal G :=
  full_of_products iso l (fun g p a move q => fields g p a move ((fricke_iff move).mpr q))

#print axioms fricke_iff
#print axioms leech_iff_nonfricke
#print axioms full_of_fricke_products
#check full_of_fricke_products
end MonsterRoute.Modular
end
