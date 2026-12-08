import EvenPoles
import OddFunction

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical
open scoped _root_.Modular

abbrev cusp (δ : SL(2,ℤ)) := mapGL ℝ δ • cuspInfty

theorem orbit_rate {f : ℍ → ℂ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (H : IsNormalizedHauptmodul Γ f) (δ : SL(2,ℤ)) (B : GL (Fin 2) ℝ)
    (p : 0 < B.det.val) (fix : ∀ z : ℍ, f (B • z) = f z)
    (e : B • cuspInfty = cusp δ) :
    ∃ r : ℝ, 0 < r ∧ Rate (fun z : ℍ => f (δ • z)) r := by
  let A := B⁻¹ * mapGL ℝ δ
  have tri : A 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp (by
    unfold A
    rw [mul_smul,← show B • cuspInfty = mapGL ℝ δ • cuspInfty from e,inv_smul_smul])
  have d : 0 < A.det.val := by
    unfold A
    rw [map_mul,Units.val_mul,det_val_mapGL,map_inv,Units.val_inv_eq_inv_val]
    positivity
  have n : A 1 1 ≠ 0 := fun h => by
    simp [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,tri,h] at d
  have eq (z : ℍ) : f (A • z) = f (δ • z) := by
    rw [← fix (A • z)]
    unfold A
    rw [mul_smul,smul_inv_smul]
    rfl
  have t := (infinity_rate H).tri A d tri
  simp only [eq] at t
  exact ⟨_,by positivity,t⟩

theorem finite_value {f : ℍ → ℂ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (G : IsMoonshineGroup Γ M) (H : IsNormalizedHauptmodul Γ f)
    (δ : SL(2,ℤ)) {v : ℂ} (lim : Tendsto (fun z : ℍ => f (δ • z)) atImInfty (𝓝 v)) :
    IsOtherCusp Γ (cusp δ) ∧ HasCuspValue f (cusp δ) v := by
  have other : IsOtherCusp Γ (cusp δ) := by
    refine ⟨G.2.2.2.isCusp_iff.mpr (isCusp_SL2Z_iff'.mpr ⟨δ,rfl⟩),?_⟩
    intro γ h e
    obtain ⟨r,p,t⟩ := orbit_rate H δ γ (by rw [G.2.1.det_eq h]; exact one_pos) (H.invariant _ h) e
    exact p.ne' (t.unique (Rate.finite lim))
  obtain ⟨b,hb⟩ := H.cuspFinite _ other
  have t : Tendsto (fun z : ℍ => f (δ • z)) atImInfty (𝓝 b) :=
    hb _ ⟨by rw [det_val_mapGL]; exact one_pos,rfl⟩
  exact ⟨other,tendsto_nhds_unique t lim ▸ hb⟩

theorem positive_column (p : OnePoint ℝ) (h : IsCusp p 𝒮ℒ) :
    ∃ (δ : SL(2,ℤ)) (v : ℕ), δ 1 0 = v ∧ p = cusp δ := by
  obtain ⟨σ,rfl⟩ := isCusp_SL2Z_iff'.mp h
  by_cases a : 0 ≤ σ 1 0
  · exact ⟨σ,_,(Int.toNat_of_nonneg a).symm,rfl⟩
  have b : 0 ≤ (-σ) 1 0 := by change 0 ≤ -(σ 1 0); omega
  refine ⟨-σ,_,(Int.toNat_of_nonneg b).symm,?_⟩
  have eq : mapGL ℝ (-σ) = -(mapGL ℝ σ) := by
    ext i j
    simp
  unfold cusp
  rw [eq,neg_smul_cuspInfty]

/-- Move the image of infinity under a symmetry to standard
coordinates by multiplication on the left by a level matrix. -/
theorem orbit_standard (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    {Γ : Subgroup (GL (Fin 2) ℝ)} (G : IsMoonshineGroup Γ M)
    (H : IsNormalizedHauptmodul Γ (mckayThompsonFun g)) (B : GL (Fin 2) ℝ) (mem : B ∈ Γ) :
    ∃ (s w : ℕ) (δ η : SL(2,ℤ)), 0 < s ∧ 0 < w ∧ orderOf g = s*w ∧ Nat.Coprime s w ∧
      δ 1 0 = s ∧ δ 1 1 = w ∧ η ∈ Gamma0 (orderOf g) ∧
      (mapGL ℝ η * B) • cuspInfty = cusp δ := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  have inf : IsCusp cuspInfty 𝒮ℒ := isCusp_SL2Z_iff'.mpr ⟨1,by simp⟩
  have c := G.2.2.2.isCusp_iff.mp ((G.2.2.2.isCusp_iff.mpr inf).smul_of_mem mem)
  obtain ⟨σ,v,d,e⟩ := positive_column _ c
  obtain ⟨r,p,t⟩ := orbit_rate H σ B (by rw [G.2.1.det_eq mem]; exact one_pos) (H.invariant _ mem) e
  let s := (orderOf g).gcd v
  let w := orderOf g / s
  have ps : 0 < s := Nat.gcd_pos_of_pos_left v pn
  have pw : 0 < w := Nat.div_pos (Nat.le_of_dvd pn (Nat.gcd_dvd_left _ _)) ps
  have ord : orderOf g = s*w := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have cop : Nat.Coprime s w := (simple_poles g move bad σ v d t p).1
  have sw : IsCoprime (s:ℤ) (w:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact cop
  obtain ⟨x,y,q⟩ := sw
  let δ := slOfDetOne y (-x) s w (by linear_combination q)
  obtain ⟨γ,hγ,b⟩ := reduce_denominator pn σ v d
  obtain ⟨k,hk⟩ := exact_match cop δ (γ*σ) rfl b
  let α := δ * upperSL k * (γ*σ)⁻¹
  have m : α ∈ Gamma0 (orderOf g) := by rw [ord]; exact hk
  refine ⟨s,w,δ,α*γ,ps,pw,ord,cop,rfl,rfl,(Gamma0 _).mul_mem m hγ,?_⟩
  have top : mapGL ℝ (upperSL k) • cuspInfty = cuspInfty :=
    OnePoint.smul_infty_eq_self_iff.mpr (by simp [upperSL])
  have eq : α * γ * σ = δ * upperSL k := by unfold α; group
  rw [mul_smul,e,cusp,← mul_smul,← map_mul,eq,map_mul,mul_smul,top]

#print axioms orbit_standard
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine AutMonster
open scoped _root_.Modular

/-- Compare the two ends of a symmetry. Its first column identifies
the pole. Its second column determines the image of zero. -/
theorem transport (g : AutVnat) (δ C : SL(2,ℤ)) (A : GL (Fin 2) ℝ)
    (det : 0 < A.det.val) (tri : A 1 0 = 0)
    (zero : (A * mapGL ℝ ModularGroup.S) • cuspInfty = cusp C)
    (fix : ∀ z : ℍ, mckayThompsonFun g (δ • A • z) = mckayThompsonFun g z)
    (w : ℕ) (pw : 0 < w) (b : ℝ)
    (phase : ∀ z : ℍ, mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ b (by positivity) z)) :
    ∃ j : ℤ, (C 0 0:ℝ) = (w:ℝ)*(j-b)*C 1 0 := by
  have d : A.det.val = A 0 0 * A 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,tri,mul_zero,sub_zero]
  have n : A 1 1 ≠ 0 := fun h => by simp [d,h] at det
  let a := A.det.val / (A 1 1)^2
  let u := A 0 1 / A 1 1
  have act (z : ℍ) : ((A • z : ℍ):ℂ) = a*(z:ℂ)+u := by
    unfold a u
    rw [coe_smul_of_det_pos det,num,denom,tri,d]
    push_cast
    have q := Complex.ofReal_ne_zero.mpr n
    simp only [zero_mul,zero_add]
    rw [show (A 0 0:ℂ) * (A 1 1:ℂ) / (A 1 1:ℂ)^2 = (A 0 0:ℂ) / (A 1 1:ℂ) by field_simp]
    field_simp
  let φ := fun z : ℍ => affine (w:ℝ)⁻¹ b (by positivity) (A • z)
  have e (z : ℍ) : (φ z:ℂ) = (((w:ℝ)⁻¹*a:ℝ):ℂ)*(z:ℂ)+(((w:ℝ)⁻¹*u+b:ℝ):ℂ) := by
    change (((w:ℝ)⁻¹:ℝ):ℂ)*((A • z : ℍ):ℂ)+b = _
    rw [act]
    push_cast
    ring
  have eq (z : ℍ) : mckayThompsonFun g (φ z) = mckayThompsonFun g z + 0 := by
    unfold φ
    rw [← phase,fix,add_zero]
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
  have pa : 0 < a := div_pos det (sq_pos_of_ne_zero n)
  obtain ⟨_,⟨j,hj⟩,_⟩ := affine_eq_of_normalized H.normalized H.normalized
    (show 0 < (w:ℝ)⁻¹*a by positivity) e eq
  have nu : u = (w:ℝ)*(j-b) := by
    have nw : (w:ℝ) ≠ 0 := by positivity
    field_simp at hj
    linarith
  have z : (mapGL ℝ C⁻¹ * (A * mapGL ℝ ModularGroup.S)) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp (by rw [mul_smul,zero,cusp,map_inv,inv_smul_smul])
  have m (i j) : (mapGL ℝ C⁻¹) i j = (((C⁻¹) i j:ℤ):ℝ) := rfl
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,m] at z
  have a0 : (mapGL ℝ ModularGroup.S) 0 0 = 0 := by change ((0:ℤ):ℝ) = 0; norm_num
  have a1 : (mapGL ℝ ModularGroup.S) 1 0 = 1 := by change ((1:ℤ):ℝ) = 1; norm_num
  rw [a0,a1] at z
  simp [Matrix.adjugate_fin_two] at z
  refine ⟨j,?_⟩
  rw [← nu]
  unfold u
  field_simp
  linarith

#print axioms transport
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
open scoped _root_.Modular

theorem no_column {s w : ℕ} (ord : N = s*w) (es : 2 ∣ s) (ow : Odd (w:ℤ))
    (δ η C : SL(2,ℤ)) (a : δ 1 0 = s) (b : δ 1 1 = w)
    (mem : η ∈ Gamma0 N) (id : δ*C = η*lowerSL 2)
    (half : (w:ℤ) ∣ 2*C 0 0) (one : w = 1 → C 1 0 ∣ C 0 0) : False := by
  have n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp mem)
  have en : (2:ℤ) ∣ η 1 0 := dvd_trans
    (by exact_mod_cast (ord.symm ▸ dvd_mul_of_dvd_left es w : 2 ∣ N)) n
  have eq : (s:ℤ)*C 0 0 + (w:ℤ)*C 1 0 = η 1 0 + η 1 1*2 := by
    have t := congrArg (fun M : SL(2,ℤ) => M 1 0) id
    change (δ.val * C.val) 1 0 = (η.val * (lowerSL 2).val) 1 0 at t
    simpa [Matrix.mul_apply,Fin.sum_univ_two,a,b,lowerSL,slOfDetOne] using t
  obtain ⟨v,hv⟩ := ow
  have wc : IsCoprime (w:ℤ) 2 := ⟨1,-v,by linear_combination hv⟩
  have x := wc.dvd_of_dvd_mul_left half
  have wn : (w:ℤ) ∣ η 1 0 := dvd_trans
    (by rw [ord,Nat.cast_mul]; exact dvd_mul_left _ _) n
  have m : (w:ℤ) ∣ η 1 1*2 := by
    rw [← dvd_add_right wn,← eq]
    exact dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_right _ _)
  have wd := wc.dvd_of_dvd_mul_right m
  obtain ⟨i,j,h⟩ := ModularGroup.bottom_row_coprime η
  have wu : (w:ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right wn i) (dvd_mul_of_dvd_right wd j)
  have w1 : w = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast wu)
  have y : (2:ℤ) ∣ C 1 0 := by
    rw [w1,Nat.cast_one,one_mul] at eq
    exact (dvd_add_right (dvd_mul_of_dvd_left (by exact_mod_cast es : (2:ℤ) ∣ s) _)).mp
      (eq.symm ▸ dvd_add en (dvd_mul_left _ _))
  obtain ⟨l,r,t⟩ := coprime_column C
  have bad : (2:ℤ) ∣ 1 := t ▸ dvd_add (dvd_mul_of_dvd_right (y.trans (one w1)) l)
    (dvd_mul_of_dvd_right y r)
  norm_num at bad

theorem separated (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (even : EvenSupport g) {Γ : Subgroup (GL (Fin 2) ℝ)} (G : IsMoonshineGroup Γ M)
    (H : IsNormalizedHauptmodul Γ (mckayThompsonFun g)) (B : GL (Fin 2) ℝ) (mem : B ∈ Γ)
    (hit : B • cusp ModularGroup.S = cusp (lowerSL 2)) : False := by
  obtain ⟨s,w,δ,η,ps,pw,ord,cop,a,b,m,e⟩ := orbit_standard g move bad G H B mem
  have lev := zero_level g (M8.autVnat_isOfFinOrder g).orderOf_pos move bad
  let D := mapGL ℝ η * B
  have det : 0 < D.det.val := by
    unfold D
    rw [map_mul,Units.val_mul,det_val_mapGL,G.2.1.det_eq mem]; norm_num
  have fix (z : ℍ) : mckayThompsonFun g (D • z) = mckayThompsonFun g z := by
    unfold D
    rw [mul_smul,← H.invariant B mem z]
    exact lev m _
  obtain ⟨r,p,t⟩ := orbit_rate H δ D det fix e
  have es := even δ r p t
  rw [a] at es
  have ow : Odd (w:ℤ) := by
    have nw : ¬ 2 ∣ w := fun h => by
      have q := Nat.dvd_gcd (by exact_mod_cast es : 2 ∣ s) h
      rw [cop.gcd_eq_one] at q
      norm_num at q
    exact ⟨(w:ℤ)/2,by omega⟩
  let C := δ⁻¹ * (η * lowerSL 2)
  let A := (mapGL ℝ δ)⁻¹ * D
  have da : 0 < A.det.val := by
    unfold A
    rw [map_mul,Units.val_mul,map_inv,Units.val_inv_eq_inv_val,det_val_mapGL,inv_one,one_mul]
    exact det
  have tri : A 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp (by
    unfold A D; rw [mul_smul,e,cusp,inv_smul_smul])
  have zero : (A * mapGL ℝ ModularGroup.S) • cuspInfty = cusp C := by
    unfold A D C cusp
    simp only [map_mul,map_inv,mul_smul]
    unfold cusp at hit
    rw [hit]
  have f (z : ℍ) : mckayThompsonFun g (δ • A • z) = mckayThompsonFun g z := by
    change mckayThompsonFun g (mapGL ℝ δ • A • z) = _
    unfold A
    rw [mul_smul,smul_inv_smul,fix]
  apply no_column ord (by exact_mod_cast es) ow δ η C a b m (by unfold C; group)
  · obtain ⟨k,q⟩ := standard_phase g move bad δ ps pw ord a p t δ ⟨a,by rw [b]⟩
    obtain ⟨j,h⟩ := transport g δ C A da tri zero f w pw _ q
    refine ⟨(2*j-k)*C 1 0,?_⟩
    have r : 2*(C 0 0:ℝ) = (w:ℝ)*((2*j-k)*C 1 0) := by linear_combination 2*h
    exact_mod_cast r
  intro w1
  subst w
  have d : δ ∈ Gamma0 (orderOf g) := by
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,a,ord,mul_one]
  obtain ⟨j,h⟩ := transport g δ C A da tri zero f 1 one_pos 0 (by
    intro z
    have q : affine ((1:ℕ):ℝ)⁻¹ 0 (by positivity) z = z := by
      apply UpperHalfPlane.ext; simp [affine]
    rw [q]; exact lev d z)
  refine ⟨j,?_⟩
  simp only [Nat.cast_one,sub_zero,one_mul] at h
  rw [mul_comm]
  exact_mod_cast h

#print axioms separated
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

theorem half_cusp (z : ℍ) :
    lowerSL 2 • z = shift (1/2) • ModularGroup.S • affine 4 2 (by norm_num) z := by
  apply UpperHalfPlane.ext
  rw [shift_coe,coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  have n : 2*(z:ℂ)+1 ≠ 0 := by
    intro h
    have a := congrArg Complex.im h
    simp [Complex.mul_im] at a
    linarith [z.im_pos]
  simp [lowerSL,slOfDetOne,ModularGroup.S,affine]
  rw [show 4*(z:ℂ)+2 = 2*(2*(z:ℂ)+1) by ring]
  field_simp
  ring_nf
  have q : 1+(z:ℂ)*2 ≠ 0 := by convert n using 1; ring
  linear_combination mul_inv_cancel₀ q

/-- If zero were a zero and all poles had even denominator at a level
divisible by four, the same value would occur at the inequivalent
cusp one half. -/
theorem no_even_support (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (four : 4 ∣ orderOf g) (even : EvenSupport g) : False := by
  obtain ⟨_,_,G,H⟩ := M8.conwayNortonConjecture_holds g
  have lim : Tendsto (fun z : ℍ => mckayThompsonFun g (ModularGroup.S • z)) atImInfty (𝓝 0) :=
    not_not.mp bad
  have lim' : Tendsto (fun z : ℍ => mckayThompsonFun g (lowerSL 2 • z)) atImInfty (𝓝 0) := by
    simpa only [half_cusp,odd_function g move bad four even,Function.comp_def,neg_zero] using
      (lim.comp (affine_tendsto 4 2 (by norm_num))).neg
  obtain ⟨a,v⟩ := finite_value G H _ lim
  obtain ⟨b,u⟩ := finite_value G H _ lim'
  obtain ⟨B,m,e⟩ := H.cuspValue_injective _ _ _ a b v u
  exact separated g move bad even G H B m e

/-- At a pole with standard bottom row (s,w), the transformation
is the unshifted Atkin–Lehner symmetry. -/
theorem unshifted (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (δ : SL(2,ℤ)) {s w : ℕ} (ps : 0 < s) (pw : 0 < w) (ord : orderOf g = s*w)
    (a : δ 1 0 = s) (b : δ 1 1 = w)
    {r : ℝ} (pos : 0 < r) (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r)
    (z : ℍ) : mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ 0 (by positivity) z) := by
  obtain ⟨k,q⟩ := standard_phase g move bad δ ps pw ord a pos h δ ⟨a,by rw [b]⟩
  have even : (2:ℤ) ∣ k := by
    by_contra n
    have odd : Odd k := ⟨k/2,by omega⟩
    have fs := four_dvd g move bad ps pw ord δ a b k odd q
    have cop := (exact_pole g move bad δ s w ps pw ord a h pos).1
    exact no_even_support g move bad (ord.symm ▸ dvd_mul_of_dvd_left fs w)
      (fun τ _ p t => even_poles g move bad ps pw ord cop δ a b k odd q τ p t)
  obtain ⟨j,rfl⟩ := even
  have lev := zero_level g (M8.autVnat_isOfFinOrder g).orderOf_pos move bad
  have mem : upperSL j ∈ Gamma0 (orderOf g) := by rw [Gamma0_mem]; simp [upperSL]
  rw [q,← lev mem (affine (w:ℝ)⁻¹ 0 (by positivity) z)]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp [affine,upperSL,slOfDetOne]

#print axioms no_even_support
#print axioms unshifted
end MonsterRoute.Modular
end
