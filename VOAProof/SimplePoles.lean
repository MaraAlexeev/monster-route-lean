import LevelMoon
import ReplicationBound
import CuspRates

/-! The local input to replication. Use the actual sector for each power
on the original grid. Nothing here assumes that the smaller order
of a power is itself a valid denominator for the twist. -/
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

theorem power_sample (g : Aut VnatVOA) (move : has_move g) (k : ℕ) (ne : g^k ≠ 1) :
    ∃ s : Sample (g^k) (orderOf g), ∃ m : ℕ, 0 < m ∧ s.w = (m:ℂ)/orderOf g := by
  obtain ⟨Y,_,e,hn,_,z,ζ,_,_,_,sec⟩ := move
  have p : 0 < orderOf g := by omega
  have q : 0 < k % orderOf g := Nat.pos_of_ne_zero fun t => ne (by
    rw [← pow_mod_orderOf g k,t,pow_zero])
  have h := sec _ q (Nat.mod_lt k p)
  unfold Sector at h
  rw [← pow_mod_orderOf g k]
  obtain ⟨M,ad,mo,T,_,ir,⟨a,ha,live,all⟩,_⟩ := h
  have low : Bottom T ((a:ℂ)/orderOf g) := by
    intro v hv
    obtain ⟨j,rfl⟩ := all v hv
    rw [Complex.add_re,show (j:ℂ)/orderOf g = ((j:ℝ)/orderOf g : ℝ) by push_cast; rfl,
      Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  exact ⟨{carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz},
    a,ha,rfl⟩

theorem rate_at_S {g : Aut VnatVOA} (s : Sample g N) (pn : 0 < N) (per : g^N = 1)
    {m : ℕ} (hm : 0 < m) (grid : s.w = (m:ℂ)/N) {r : ℝ}
    (h : Rate (fun z : ℍ => mckayThompsonFun g (ModularGroup.S • z)) r) :
    (orderOf g:ℝ)*r ≤ 1 := by
  obtain ⟨Γ,M,G,H⟩ := M8.conwayNortonConjecture_holds g
  let D := mapGL ℝ ModularGroup.S
  let c := D • cuspInfty
  have dp : D.det.val = 1 := det_val_mapGL _
  by_cases e : ∃ γ ∈ Γ, γ • cuspInfty = c
  · obtain ⟨γ,hγ,t⟩ := e
    have inv := Γ.inv_mem hγ
    have eq : (γ⁻¹ * D) • cuspInfty = cuspInfty := by
      rw [mul_smul,show D • cuspInfty = γ • cuspInfty from t.symm,inv_smul_smul]
    have pos : (γ⁻¹ * D).det.val = 1 := by
      rw [map_mul,Units.val_mul,G.2.1.det_eq inv,dp]; simp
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
    have det : (γ⁻¹).det.val = 1 := by rw [G.2.1.det_eq inv]; rfl
    have pg := (M8.autVnat_isOfFinOrder g).orderOf_pos
    obtain ⟨f,x,ex,l⟩ := pole_expansion_at (insertMoon g pg) (by simp [inserted_series])
      _ (show 0 < (γ⁻¹).det.val by rw [det]; exact one_pos) zero
      (by rw [inserted_function]; exact H.invariant _ inv)
    rw [pos,neg,neg_sq,mul_one] at T
    simp only [mul_smul,H.invariant _ inv] at T
    rw [det] at ex
    have er : r = x := (h.unique T).trans ex.symm
    rw [er,mul_comm]
    exact pole_bound s pn per moon_good.2.1 moon_good.2.2 moon_charge hm grid l
  have other : IsOtherCusp Γ c :=
    ⟨G.2.2.2.isCusp_iff.mpr (isCusp_SL2Z_iff'.mpr ⟨ModularGroup.S,rfl⟩),
      fun γ h eq => e ⟨γ,h,eq⟩⟩
  obtain ⟨v,hv⟩ := H.cuspFinite c other
  have lim : Tendsto (fun z : ℍ => mckayThompsonFun g (ModularGroup.S • z)) atImInfty (𝓝 v) :=
    hv D ⟨by rw [dp]; exact one_pos,rfl⟩
  rw [h.unique (Rate.finite lim),mul_zero]
  exact zero_le_one

#print axioms rate_at_S
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical Heat Heat.Twining Fractional
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem translate_to_S (g : AutVnat) (δ : SL(2,ℤ)) (den : δ 1 0 = 1) {r : ℝ}
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r) :
    Rate (fun z : ℍ => mckayThompsonFun g (ModularGroup.S • z)) r := by
  obtain ⟨Γ,M,G,H⟩ := M8.conwayNortonConjecture_holds g
  let U := upperSL (δ 0 0)
  have mem : U ∈ Gamma0 M := by rw [Gamma0_mem]; simp [U,upperSL]
  let B := mapGL ℝ (U * ModularGroup.S)
  have d : B.det.val = 1 := det_val_mapGL _
  have col (i) : B i 0 = 1 * (mapGL ℝ δ) i 0 := by
    rw [one_mul]
    change (((U * ModularGroup.S) i 0 : ℤ) : ℝ) = ((δ i 0 : ℤ) : ℝ)
    congr 1
    change (U.val * ModularGroup.S.val) i 0 = _
    fin_cases i <;> simp [U,upperSL,slOfDetOne,ModularGroup.S,Matrix.mul_apply,Fin.sum_univ_two,den]
  have t := column_rate δ h B (by rw [d]; exact one_pos) 1 col
  rw [d,one_pow,div_one,one_mul] at t
  have eq (z : ℍ) : mckayThompsonFun g (B • z) = mckayThompsonFun g (ModularGroup.S • z) := by
    change mckayThompsonFun g ((U * ModularGroup.S) • z) = _
    rw [mul_smul]
    exact H.invariant _ (G.2.2.1 ⟨U,mem,rfl⟩) _
  simpa only [eq] using t

/-- For every power, the order times the exponential rate is at most
the positive denominator of the reduced cusp. -/
theorem every_pole (g : Aut VnatVOA) (move : has_move g) (k : ℕ) (δ : SL(2,ℤ))
    {s : ℕ} (pos : 0 < s) (den : δ 1 0 = s) {r : ℝ}
    (h : Rate (fun z : ℍ => mckayThompsonFun (g^k) (δ • z)) r) :
    (orderOf (g^k):ℝ)*r ≤ s := by
  apply global_rate g _ k δ pos den h
  intro j σ d t w
  by_cases e : g^j = 1
  · rw [e,orderOf_one,Nat.cast_one,one_mul]
    rw [e,mckayThompsonFun_one] at w
    simp only [VOA.jInvariant_smul] at w
    obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds 1
    rw [mckayThompsonFun_one] at H
    exact (w.unique (infinity_rate H)).le
  obtain ⟨x,m,hm,grid⟩ := power_sample g move j e
  exact rate_at_S x (M8.autVnat_isOfFinOrder g).orderOf_pos
    (by rw [← pow_mul,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]) hm grid
    (translate_to_S _ σ d w)

#print axioms every_pole
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

/-- A period at a pole must contain a whole number of leading cycles. -/
theorem whole_period {f : ℍ → ℂ} {r : ℝ} (h : Rate f r) (pos : 0 < r)
    (w : ℕ) (pw : 0 < w) (per : ∀ z : ℍ, f (upperSL w • z) = f z) :
    1 ≤ (w:ℝ)*r := by
  obtain ⟨c,hc,n⟩ := h.term
  let u := Complex.exp (2*π*Complex.I*r*w)
  have eq (z : ℍ) : damp r (upperSL w • z) = u * damp r z := by
    have e : ((upperSL w • z : ℍ):ℂ) = (z:ℂ)+w := by
      rw [specialLinearGroup_apply]
      simp [upperSL,slOfDetOne]
    unfold damp u
    rw [e,← Complex.exp_add]
    congr 1
    ring
  let A := mapGL ℝ (upperSL w)
  have tri : A 1 0 = 0 := by simp [A,upperSL]
  have t : Tendsto (fun z : ℍ => upperSL w • z) atImInfty atImInfty :=
    tendsto_smul_atImInfty tri
  unfold Leading at hc
  have q := hc.comp t
  simp only [Function.comp_def,eq,per,mul_assoc] at q
  have one : u = 1 := mul_right_cancel₀ (n pos) ((tendsto_nhds_unique (hc.const_mul u) q).trans
    (one_mul c).symm)
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp one
  have v : (w:ℝ)*r = k := by
    have e : ((w:ℂ)*r)*(2*π*Complex.I) = (k:ℂ)*(2*π*Complex.I) := by rw [← hk]; ring
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero e
  have kp : (0:ℝ) < k := v ▸ (show 0 < (w:ℝ)*r by positivity)
  have pk : (0:ℤ) < k := by exact_mod_cast kp
  rw [v]
  exact_mod_cast (show (1:ℤ) ≤ k by omega)

theorem width_mem (δ : SL(2,ℤ)) (w : ℕ) (d : (N:ℤ) ∣ (δ 1 0)^2*w) :
    δ * upperSL w * δ⁻¹ ∈ Gamma0 N := by
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : (δ * upperSL w * δ⁻¹) 1 0 = -((δ 1 0)^2*w) := by
    change ((δ.val * (upperSL w).val) * (δ⁻¹).val) 1 0 = _
    simp [Matrix.mul_apply,Fin.sum_univ_two,upperSL,slOfDetOne,Matrix.adjugate_fin_two]
    ring
  rw [e]
  exact dvd_neg.mpr d

theorem pole_width {f : ℍ → ℂ} (level : Gamma0 N ≤ fixes f) (δ : SL(2,ℤ))
    {r : ℝ} (h : Rate (fun z : ℍ => f (δ • z)) r) (pos : 0 < r)
    (w : ℕ) (pw : 0 < w) (d : (N:ℤ) ∣ (δ 1 0)^2*w) : 1 ≤ (w:ℝ)*r := by
  apply whole_period h pos w pw
  intro z
  have t := level (width_mem δ w d) (δ • z)
  simpa only [mul_smul,inv_smul_smul] using t

#print axioms pole_width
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

/-- If the denominator divides the level, a positive rate forces it
to be an exact divisor, and the pole has order one in the local parameter. -/
theorem exact_pole (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (δ : SL(2,ℤ)) (s w : ℕ) (ps : 0 < s) (pw : 0 < w) (ord : orderOf g = s*w)
    (den : δ 1 0 = s) {r : ℝ} (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r)
    (pos : 0 < r) : Nat.Coprime s w ∧ (w:ℝ)*r = 1 := by
  have pn : 0 < orderOf g := ord.symm ▸ mul_pos ps pw
  have lev := zero_level g pn move bad
  have upper := every_pole g move 1 δ ps den (by simpa only [pow_one] using h :
      Rate (fun z : ℍ => mckayThompsonFun (g^1) (δ • z)) r)
  rw [pow_one,ord,Nat.cast_mul,mul_assoc] at upper
  have sp : (0:ℝ) < s := by exact_mod_cast ps
  have wr : (w:ℝ)*r ≤ 1 := (mul_le_mul_iff_right₀ sp).mp (by simpa using upper)
  have minw (v : ℕ) (pv : 0 < v) (d : w ∣ s*v) : w ≤ v := by
    have le := pole_width lev δ h pos v pv (by
      rw [ord,den,sq,mul_assoc,Nat.cast_mul]
      exact mul_dvd_mul_left _ (by exact_mod_cast d))
    exact_mod_cast (mul_le_mul_iff_left₀ pos).mp (wr.trans le)
  refine ⟨?_,le_antisymm wr (pole_width lev δ h pos w pw ?_)⟩
  · let a := s.gcd w
    have pa : 0 < a := Nat.gcd_pos_of_pos_left w ps
    have aw : a ∣ w := Nat.gcd_dvd_right s w
    obtain ⟨v,e⟩ := aw
    have pv : 0 < v := Nat.pos_of_ne_zero (by intro t; simp [t] at e; omega)
    have sa : a ∣ s := Nat.gcd_dvd_left s w
    have le := minw v pv (e.symm ▸ mul_dvd_mul_right sa v)
    change a = 1
    nlinarith
  · rw [ord,den,sq,mul_assoc,Nat.cast_mul]
    exact mul_dvd_mul_left _ (dvd_mul_left _ _)

#print axioms exact_pole
end MonsterRoute.Modular
end

/-! Two elementary facts about cusps of Gamma0. Reduce the denominator
by a row operation. At an exact divisor a translation then suffices to
match any two representatives. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}


theorem adjusted_row (pn : 0 < N) {a b : ℤ} (ab : IsCoprime a b) :
    ∃ u v : ℤ, u*a+v*b = 1 ∧ IsCoprime ((N:ℤ)*u) v := by
  obtain ⟨x,y,h⟩ := ab
  have ya : IsCoprime y a := ⟨b,x,by linear_combination h⟩
  obtain ⟨t,hv⟩ := choose_top pn ya
  let u := x-t*b
  let v := y+t*a
  have e : u*a+v*b = 1 := by unfold u v; linear_combination h
  have uv : IsCoprime u v := ⟨a,b,by linear_combination e⟩
  exact ⟨u,v,e,hv.symm.mul_left uv⟩

theorem reduce_denominator (pn : 0 < N) (δ : SL(2,ℤ)) (s : ℕ) (den : δ 1 0 = s) :
    ∃ γ ∈ Gamma0 N, (γ * δ) 1 0 = (N.gcd s : ℤ) := by
  let d := N.gcd s
  let w := N / d
  let b := s / d
  have pd : 0 < d := Nat.gcd_pos_of_pos_left s pn
  have wd : (w:ℤ)*d = N := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left N s)
  have bd : (b:ℤ)*d = δ 1 0 := by
    rw [den]; exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right N s)
  have wb : IsCoprime (w:ℤ) (b:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd pd
  have ab := (coprime_column δ).of_isCoprime_of_dvd_right
    (show (b:ℤ) ∣ δ 1 0 from ⟨d,bd.symm⟩)
  obtain ⟨u,v,h,x,y,e⟩ := adjusted_row pn (wb.mul_left ab)
  let γ := slOfDetOne y (-x) ((N:ℤ)*u) v (by linear_combination e)
  refine ⟨γ,?_,?_⟩
  · rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right (N:ℤ) u
  · change (γ.val * δ.val) 1 0 = (d:ℤ)
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change (N:ℤ)*u*δ 0 0 + v*δ 1 0 = _
    rw [← wd,← bd]
    linear_combination (d:ℤ)*h

theorem exact_match {s w : ℕ} (cop : Nat.Coprime s w)
    (δ σ : SL(2,ℤ)) (a : δ 1 0 = s) (b : σ 1 0 = s) :
    ∃ t : ℤ, δ * upperSL t * σ⁻¹ ∈ Gamma0 (s*w) := by
  have sw : IsCoprime (s:ℤ) (w:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact cop
  obtain ⟨x,y,e⟩ := sw
  let z := σ 1 1 - δ 1 1
  refine ⟨x*z,?_⟩
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
  refine ⟨y*z,?_⟩
  change ((δ.val * (upperSL (x*z)).val) * (σ⁻¹).val) 1 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,upperSL,slOfDetOne,Matrix.adjugate_fin_two,a,b]
  unfold z
  linear_combination -(s:ℤ)*(σ 1 1 - δ 1 1)*e

#print axioms reduce_denominator
#print axioms exact_match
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

/-- Under a putative zero, *every* pole has a simple leading term.
For a cusp with denominator s, including infinity at s = 0, set
d = gcd(N,s). Then d is exact and the rate is 1/(N/d). -/
theorem simple_poles (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (δ : SL(2,ℤ)) (s : ℕ) (den : δ 1 0 = s) {r : ℝ}
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r) (pos : 0 < r) :
    let d := (orderOf g).gcd s
    let w := orderOf g / d
    Nat.Coprime d w ∧ (w:ℝ)*r = 1 := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  obtain ⟨γ,mem,e⟩ := reduce_denominator pn δ s den
  have fix : ∀ z : ℍ, mckayThompsonFun g (γ • z) = mckayThompsonFun g z :=
    zero_level g pn move bad mem
  have k : Rate (fun z : ℍ => mckayThompsonFun g ((γ*δ) • z)) r := by
    simpa only [mul_smul,fix] using h
  have pd := Nat.gcd_pos_of_pos_left s pn
  have prod := Nat.mul_div_cancel' (Nat.gcd_dvd_left (orderOf g) s)
  exact exact_pole g move bad _ _ _ pd
    (Nat.div_pos (Nat.le_of_dvd pn (Nat.gcd_dvd_left _ _)) pd) prod.symm e k pos

#print axioms simple_poles
end MonsterRoute.Modular
end
