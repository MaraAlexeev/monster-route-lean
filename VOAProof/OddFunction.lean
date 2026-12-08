import LevelMoon
import Mathlib.NumberTheory.ModularForms.NormTrace
import HalfPhase
import EvenPoles

/-! The maximum principle in the form needed here. Having a finite limit
at each integral cusp suffices. There is no need to construct a compact
modular curve or count its divisors. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open scoped ModularForm
open ModularForm

theorem constant_at_level (pn : 0 < N) {f : ℍ → ℂ}
    (lev : Gamma0 N ≤ fixes f) (holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (lim : ∀ δ : SL(2,ℤ), ∃ c, Tendsto (fun z : ℍ => f (δ • z)) atImInfty (𝓝 c)) :
    ∃ c, ∀ z, f z = c := by
  let _ : NeZero N := ⟨pn.ne'⟩
  let F : ModularForm (gamma0GL N) 0 :=
    { toFun := f
      holo' := holo
      slash_action_eq' := by
        rintro _ ⟨δ,h,rfl⟩
        change f ∣[(0:ℤ)] δ = f
        funext z
        simp [SL_slash_apply]
        exact lev h z
      bdd_at_cusps' := by
        intro c hc
        have t := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma0GL N)).mp hc
        obtain ⟨δ,e⟩ := isCusp_SL2Z_iff'.mp t
        refine (OnePoint.isBoundedAt_iff_exists_SL2Z t).mpr ⟨δ,e.symm,?_⟩
        obtain ⟨b,hb⟩ := lim δ
        have q : f ∣[(0:ℤ)] δ = fun z => f (δ • z) := by
          funext z
          simp [SL_slash_apply]
        rw [q]
        exact hb.isBigO_one ℝ }
  obtain ⟨c,hc⟩ := ModularForm.eq_const_of_weight_zero F
  exact ⟨c,fun z => congrFun hc z⟩

#print axioms constant_at_level
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}


def shift (t : ℝ) := glUpperTri 1 t 1 (by norm_num)

theorem shift_det (t : ℝ) : (shift t).det.val = 1 := by
  simp [shift,Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]

theorem shift_coe (t : ℝ) (z : ℍ) : ((shift t • z : ℍ):ℂ) = (z:ℂ)+t := by
  unfold shift
  rw [coe_glUpperTri_smul _ (by norm_num)]
  simp

theorem odd_top (δ : SL(2,ℤ)) (c : (2:ℤ) ∣ δ 1 0) : Odd (δ 0 0) ∧ Odd (δ 1 1) := by
  have det := δ.property
  rw [Matrix.det_fin_two] at det
  obtain ⟨v,e⟩ := c
  rw [e] at det
  have o : Odd (δ 0 0 * δ 1 1) := ⟨δ 0 1*v,by linear_combination det⟩
  exact Int.odd_mul.mp o

/-- Translation by a half normalizes Gamma0 when four divides the level. -/
theorem half_normal (four : 4 ∣ N) (δ : SL(2,ℤ)) (mem : δ ∈ Gamma0 N) :
    ∃ γ ∈ Gamma0 N, shift (1/2) * mapGL ℝ δ = mapGL ℝ γ * shift (1/2) := by
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp mem)
  obtain ⟨u,h⟩ := (show (4:ℤ) ∣ δ 1 0 from
    dvd_trans (by exact_mod_cast four : (4:ℤ) ∣ N) d)
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := odd_top δ (by omega)
  have det := δ.property
  rw [Matrix.det_fin_two,h,a,b] at det
  let γ := slOfDetOne (2*i+1+2*u) (δ 0 1+j-i-u) (δ 1 0) (2*j+1-2*u)
    (by rw [h]; linear_combination det)
  refine ⟨γ,?_,?_⟩
  · rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact d
  apply Units.ext
  simp only [Units.val_mul,shift,glUpperTri_val,γ,mapGL_slOfDetOne_val]
  ext i' j'
  fin_cases i' <;> fin_cases j' <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,a,b,h] <;> ring

/-- At an even exact pole the same half shift translates the cusp
coordinate by half its width, up to a level symmetry. -/
theorem half_at_pole (δ : SL(2,ℤ)) (w : ℕ) (ow : Odd (w:ℤ))
    (u : ℤ) (c : δ 1 0 = 4*u) (div : (N:ℤ) ∣ δ 1 0*w) :
    ∃ γ ∈ Gamma0 N, shift (1/2) * mapGL ℝ δ =
      mapGL ℝ γ * mapGL ℝ δ * shift ((w:ℝ)/2) := by
  have oa := (odd_top δ (by omega)).1
  obtain ⟨v,e⟩ := (oa.mul oa).mul ow
  let a := δ 0 0
  change a*a*(w:ℤ) = 2*v+1 at e
  let γ := slOfDetOne (1+2*a*u*w+4*u^2*w) (-v-a*u*w) (8*u^2*w) (1-2*a*u*w)
    (by linear_combination -4*u^2*(w:ℤ)*e)
  refine ⟨γ,?_,?_⟩
  · rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (N:ℤ) ∣ 8*u^2*w
    rw [c] at div
    convert dvd_mul_of_dvd_left div (2*u) using 1
    ring
  have det := δ.property
  rw [Matrix.det_fin_two,c] at det
  have dr : (δ 0 0:ℝ)*δ 1 1 - (δ 0 1:ℝ)*(4*u) = 1 := by exact_mod_cast det
  have er : (δ 0 0:ℝ)*δ 0 0*w = 2*v+1 := by exact_mod_cast e
  apply Units.ext
  simp only [Units.val_mul,shift,glUpperTri_val,γ,mapGL_slOfDetOne_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp [c,a]
  · linear_combination -2*(u:ℝ)*er
  · linear_combination ((δ 0 0:ℝ)+2*u)*(w:ℝ)/2*dr - ((δ 1 1:ℝ)/2+(u:ℝ)*w)*er
  · ring
  · linear_combination 2*(u:ℝ)*w*dr

#print axioms half_normal
#print axioms half_at_pole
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

def pair (f : ℍ → ℂ) (z : ℍ) := f z + f (shift (1/2) • z)

theorem shift_twice {f : ℍ → ℂ} (lev : Gamma0 N ≤ fixes f) (z : ℍ) :
    f (shift (1/2) • shift (1/2) • z) = f z := by
  have u : upperSL 1 ∈ Gamma0 N := by rw [Gamma0_mem]; simp [upperSL]
  have e : shift (1/2) • shift (1/2) • z = upperSL 1 • z := by
    apply UpperHalfPlane.ext
    rw [shift_coe,shift_coe,coe_specialLinearGroup_apply]
    simp [upperSL,slOfDetOne]
    ring
  rw [e]
  exact lev u z

theorem pair_level {f : ℍ → ℂ} (lev : Gamma0 N ≤ fixes f) (four : 4 ∣ N) :
    Gamma0 N ≤ fixes (pair f) := by
  intro δ mem z
  obtain ⟨γ,t,e⟩ := half_normal four δ mem
  unfold pair
  rw [lev mem z]
  change _ + f (shift (1/2) • mapGL ℝ δ • z) = _
  rw [← mul_smul,e,mul_smul]
  exact congrArg (f z + ·) (lev t _)

theorem shift_q (z : ℍ) : qPar (shift (1/2) • z) = -qPar z := by
  unfold qPar Function.Periodic.qParam
  rw [shift_coe]
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*((z:ℂ)+1/2)/1 = 2*π*Complex.I*z/1 + π*Complex.I by ring,
    Complex.exp_add,Complex.exp_pi_mul_I]
  ring

theorem pair_infty (g : AutVnat) : Tendsto (pair (mckayThompsonFun g)) atImInfty (𝓝 0) := by
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
  have tri : shift (1/2) 1 0 = 0 := by simp [shift]
  have q := H.normalized.add (H.normalized.comp (tendsto_smul_atImInfty tri))
  rw [add_zero] at q
  refine q.congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply,shift_q,inv_neg,pair]
  ring

theorem affine_tendsto (r b : ℝ) (p : 0 < r) :
    Tendsto (affine r b p) atImInfty atImInfty := by
  let L := glUpperTri r b 1 (by positivity)
  have eq : affine r b p = fun z : ℍ => L • z := by
    funext z
    apply UpperHalfPlane.ext
    unfold L
    rw [coe_glUpperTri_smul _ (by positivity)]
    simp [affine]
  rw [eq]
  exact tendsto_smul_atImInfty (by simp [L])

theorem pair_pole (g : AutVnat) (lev : Gamma0 N ≤ fixes (mckayThompsonFun g))
    (δ : SL(2,ℤ)) {r : ℝ} (pos : 0 < r)
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r)
    (w : ℕ) (wr : (w:ℝ)*r = 1) (ow : Odd (w:ℤ)) (four : (4:ℤ) ∣ δ 1 0)
    (div : (N:ℤ) ∣ δ 1 0*w) :
    Tendsto (fun z : ℍ => pair (mckayThompsonFun g) (δ • z)) atImInfty (𝓝 0) := by
  obtain ⟨u,c⟩ := four
  obtain ⟨γ,t,e⟩ := half_at_pole δ w ow u c div
  obtain ⟨b,hb⟩ := affine_pole g δ pos h
  apply ((pair_infty g).comp (affine_tendsto r b pos)).congr'
  refine Eventually.of_forall fun z => ?_
  have a : affine r b pos (shift ((w:ℝ)/2) • z) = shift (1/2) • affine r b pos z := by
    apply UpperHalfPlane.ext
    rw [shift_coe]
    change (r:ℂ)*((shift ((w:ℝ)/2) • z : ℍ):ℂ)+b = (r:ℂ)*(z:ℂ)+b+_
    rw [shift_coe]
    push_cast
    have q : (w:ℂ)*r = 1 := by exact_mod_cast wr
    linear_combination q/2
  simp only [Function.comp_apply,pair,hb]
  congr 1
  change _ = mckayThompsonFun g (shift (1/2) • mapGL ℝ δ • z)
  rw [← mul_smul,e,mul_smul,mul_smul,← a,← hb]
  exact (lev t _).symm

#print axioms pair_pole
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

def EvenSupport (g : AutVnat) : Prop :=
  ∀ (δ : SL(2,ℤ)) (r : ℝ), 0 < r →
    Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r → (2:ℤ) ∣ δ 1 0

theorem exact_even {n s : ℕ} (four : 4 ∣ n) (two : 2 ∣ s)
    (cop : Nat.Coprime (n.gcd s) (n / n.gcd s)) :
    4 ∣ s ∧ Odd ((n / n.gcd s:ℕ):ℤ) := by
  have fs : 4 ∣ s := Classical.byContradiction fun h => not_exact_twice n s four two h cop
  have t : 2 ∣ n.gcd s := Nat.dvd_gcd (by omega) two
  have no : ¬ 2 ∣ n / n.gcd s := fun d => by
    have q := Nat.dvd_gcd t d
    rw [cop.gcd_eq_one] at q
    norm_num at q
  exact ⟨fs,⟨((n / n.gcd s:ℕ):ℤ)/2,by omega⟩⟩

theorem cancels (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (four : 4 ∣ orderOf g) (even : EvenSupport g)
    (δ : SL(2,ℤ)) {r : ℝ} (pos : 0 < r)
    (h : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r) :
    Tendsto (fun z : ℍ => pair (mckayThompsonFun g) (δ • z)) atImInfty (𝓝 0) := by
  have aux (σ : SL(2,ℤ)) (s : ℕ) (d : σ 1 0 = s)
      (t : Rate (fun z : ℍ => mckayThompsonFun g (σ • z)) r) :
      Tendsto (fun z : ℍ => pair (mckayThompsonFun g) (σ • z)) atImInfty (𝓝 0) := by
    obtain ⟨cop,e⟩ := simple_poles g move bad σ s d t pos
    have two := even σ r pos t
    rw [d] at two
    obtain ⟨fs,ow⟩ := exact_even four (by exact_mod_cast two : 2 ∣ s) cop
    apply pair_pole g (zero_level g (M8.autVnat_isOfFinOrder g).orderOf_pos move bad)
      σ pos t _ e ow
    · rw [d]; exact_mod_cast fs
    rw [d,← Nat.cast_mul]
    have m := mul_dvd_mul_right (Nat.gcd_dvd_right (orderOf g) s) ((orderOf g) / (orderOf g).gcd s)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at m
    exact_mod_cast m
  by_cases p : 0 ≤ δ 1 0
  · exact aux δ _ (Int.toNat_of_nonneg p).symm h
  have q : (-δ) 1 0 = -(δ 1 0) := rfl
  have e := aux (-δ) _ (Int.toNat_of_nonneg (show 0 ≤ (-δ) 1 0 by rw [q]; omega)).symm
    (by simpa only [ModularGroup.SL_neg_smul] using h)
  simpa only [ModularGroup.SL_neg_smul] using e

theorem shifted_cusp (δ : SL(2,ℤ)) :
    ∃ (σ : SL(2,ℤ)) (A : GL (Fin 2) ℝ), A 1 0 = 0 ∧
      ∀ z : ℍ, shift (1/2) • δ • z = σ • A • z := by
  let B := shift (1/2) * mapGL ℝ δ
  have e : ∃ σ : SL(2,ℤ), (σ 0 0:ℝ)*B 1 0 = (σ 1 0:ℝ)*B 0 0 := by
    by_cases d : δ 1 0 = 0
    · exact ⟨1,by simp [B,shift,Matrix.mul_apply,Fin.sum_univ_two,d]⟩
    obtain ⟨σ,v,_,a,q⟩ := primitive_ratio (2*δ 0 0 + δ 1 0) (2*δ 1 0) (by omega)
    have t : (2*(δ 0 0:ℝ)+δ 1 0)*v = 2*(δ 1 0:ℝ)*σ 0 0 := by exact_mod_cast q
    refine ⟨σ,?_⟩
    simp [B,shift,Matrix.mul_apply,Fin.sum_univ_two,a]
    linarith
  obtain ⟨σ,h⟩ := e
  refine ⟨σ,(mapGL ℝ σ)⁻¹*B,?_,fun z => ?_⟩
  · rw [← map_inv]
    change ((mapGL ℝ σ⁻¹).val * B.val) 1 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    have m (j) : (mapGL ℝ σ⁻¹) 1 j = (((σ⁻¹) 1 j:ℤ):ℝ) := rfl
    rw [m,m]
    simp [Matrix.adjugate_fin_two]
    linarith
  change _ = mapGL ℝ σ • ((mapGL ℝ σ)⁻¹ * B) • z
  rw [mul_smul,smul_inv_smul]
  unfold B
  rw [mul_smul]
  rfl

theorem regular_or_pair (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (four : 4 ∣ orderOf g) (even : EvenSupport g) (δ : SL(2,ℤ)) :
    (∃ c, Tendsto (fun z : ℍ => mckayThompsonFun g (δ • z)) atImInfty (𝓝 c)) ∨
    Tendsto (fun z : ℍ => pair (mckayThompsonFun g) (δ • z)) atImInfty (𝓝 0) := by
  obtain ⟨r,h⟩ := moon_rate g δ
  rcases h.nonneg.eq_or_lt with e|p
  · subst r
    obtain ⟨c,t,_⟩ := h.term
    exact Or.inl ⟨c,by simpa [Leading,damp] using t⟩
  exact Or.inr (cancels g move bad four even δ p h)

theorem odd_function (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (four : 4 ∣ orderOf g) (even : EvenSupport g) (z : ℍ) :
    mckayThompsonFun g (shift (1/2) • z) = -mckayThompsonFun g z := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  have lev := zero_level g pn move bad
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
  have holo := H.holomorphic.add (H.holomorphic.comp
    (mdifferentiable_smul (show 0 < (shift (1/2)).det.val by rw [shift_det]; exact one_pos)))
  have lim (δ : SL(2,ℤ)) : ∃ c, Tendsto (fun z : ℍ => pair (mckayThompsonFun g) (δ • z))
      atImInfty (𝓝 c) := by
    rcases regular_or_pair g move bad four even δ with ⟨a,h⟩|t
    · obtain ⟨σ,A,tri,e⟩ := shifted_cusp δ
      have ta := tendsto_smul_atImInfty tri
      rcases regular_or_pair g move bad four even σ with ⟨b,k⟩|t
      · exact ⟨a+b,by simpa only [pair,e,Function.comp_def] using h.add (k.comp ta)⟩
      refine ⟨0,(t.comp ta).congr' (Eventually.of_forall fun y => ?_)⟩
      simp only [Function.comp_apply,← e,pair,shift_twice lev]
      exact add_comm _ _
    exact ⟨0,t⟩
  obtain ⟨c,eq⟩ := constant_at_level pn (pair_level lev four) holo lim
  have t := pair_infty g
  have zero := tendsto_nhds_unique (show Tendsto (pair (mckayThompsonFun g)) atImInfty (𝓝 c) by
    exact tendsto_const_nhds.congr (fun y => (eq y).symm)) t
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (eq z).trans zero)

#print axioms odd_function
end MonsterRoute.Modular
end
