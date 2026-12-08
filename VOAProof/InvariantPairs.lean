import TraceRoute
import VOA.Moonshine.MoonshineLRCommutantFinal
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine AutMonster MonsterAction MonsterGriess GriessDictionary
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000

/-! The rational commutant controls state-valued pairings. We first
separate values by rational linear functionals, then extend the two
coefficients in the Griess basis. No irreducibility over a new field
is assumed. -/

private theorem rational_pair (F : LinearMap.BilinForm ℚ SpaceB)
    (h : ∀ g ∈ Generated.Gmat, ∀ x y, F (g x) (g y) = F x y) :
    ∃ a b : ℚ, ∀ x y, F x y = a * bform x y +
      b * (bform x griessIdentityVec * bform y griessIdentityVec) := by
  let e := bform.toDual bform_nondegenerate
  let T := e.symm.toLinearMap.comp F
  have t (x y) : bform (T x) y = F x y :=
    LinearMap.congr_fun (e.apply_symm_apply (F x)) y
  have comm (g) (hg : g ∈ Generated.Gmat) (x) : T (g x) = g (T x) := by
    apply e.injective
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := g.surjective z
    change bform (T (g x)) (g y) = bform (g (T x)) (g y)
    rw [t,h g hg,(mem_AutO.mp (Generated.Gmat_le_AutO hg)).2,t]
  obtain ⟨a,b,eq⟩ := ConwayNorton.M8.gmatCommutantScalar T comm
  refine ⟨a,b/24,fun x y => ?_⟩
  rw [← t,eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.id_apply,griessUnitProj_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [bform_symm griessIdentityVec y]
  ring

private theorem vector_pair {X E : Type} [AddCommGroup E] [Module ℚ E]
    (F : X → E) (p q : X → ℚ) (z : X) (hz : q z ≠ 0)
    (h : ∀ l : Module.Dual ℚ E, ∃ a b : ℚ, ∀ x, l (F x) = a * p x + b * q x) :
    ∃ A B : E, ∀ x, F x = p x • A + q x • B := by
  let r := fun x => p x - q x / q z * p z
  let G := fun x => F x - (q x / q z) • F z
  have hg (l : Module.Dual ℚ E) : ∃ a : ℚ, ∀ x, l (G x) = r x * a := by
    obtain ⟨a,b,e⟩ := h l
    refine ⟨a,fun x => ?_⟩
    simp only [G,r,map_sub,map_smul,smul_eq_mul,e]
    field_simp
    ring
  have one : ∃ A : E, ∀ x, G x = r x • A := by
    by_cases nz : ∃ y, r y ≠ 0
    · obtain ⟨y,hy⟩ := nz
      refine ⟨(r y)⁻¹ • G y, fun x => sub_eq_zero.mp
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun l => ?_)⟩
      obtain ⟨a,e⟩ := hg l
      simp only [map_sub,map_smul,smul_eq_mul,e]
      field_simp
      ring
    push Not at nz
    refine ⟨0,fun x => sub_eq_zero.mp
      ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun l => ?_)⟩
    obtain ⟨a,e⟩ := hg l
    simp [e,nz x]
  obtain ⟨A,e⟩ := one
  refine ⟨A,(q z)⁻¹ • (F z - p z • A),fun x => ?_⟩
  have ex := sub_eq_iff_eq_add.mp (show F x - (q x / q z) • F z = r x • A from e x)
  rw [ex]
  dsimp only [r]
  simp only [div_eq_mul_inv,sub_smul,smul_sub,← mul_smul,mul_assoc]
  abel



abbrev MoonTwo := ↥(VnatVOA.grading 2)
private def pullPair (F : MoonTwo →ₗ[ℂ] MoonTwo →ₗ[ℂ] Vnat)
    (l : Module.Dual ℚ Vnat) : LinearMap.BilinForm ℚ SpaceB where
  toFun x :=
    { toFun := fun y => l (F (griessNat x) (griessNat y))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro q y
        rw [griessNat_smul,map_smul (F (griessNat x)),Rat.cast_smul_eq_qsmul,map_smul l]
        rfl }
  map_add' := by intros; apply LinearMap.ext; intro; simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply]
  map_smul' := by
    intro q x; apply LinearMap.ext; intro y
    change l (F (griessNat (q • x)) (griessNat y)) = q • l (F (griessNat x) (griessNat y))
    rw [griessNat_smul,map_smul F,LinearMap.smul_apply,Rat.cast_smul_eq_qsmul,map_smul l]

private def pairFormula (A B : Vnat) : MoonTwo →ₗ[ℂ] MoonTwo →ₗ[ℂ] Vnat where
  toFun x :=
    { toFun := fun y => SimpleNat.natForm x y • A +
        (SimpleNat.natForm x VnatVOA.conformalVector *
          SimpleNat.natForm y VnatVOA.conformalVector) • B
      map_add' := by
        intros
        simp only [Submodule.coe_add,map_add,LinearMap.add_apply,mul_add,add_smul]
        abel
      map_smul' := by
        intros
        simp only [RingHom.id_apply,Submodule.coe_smul,map_smul,LinearMap.smul_apply,
          smul_eq_mul,smul_add,smul_smul]
        rw [mul_left_comm] }
  map_add' := by
    intros; apply LinearMap.ext; intro
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,map_add,
      LinearMap.add_apply,add_mul,add_smul]
    abel
  map_smul' := by
    intros; apply LinearMap.ext; intro
    simp only [LinearMap.coe_mk,AddHom.coe_mk,RingHom.id_apply,Submodule.coe_smul,
      map_smul,LinearMap.smul_apply,smul_eq_mul,smul_add,smul_smul,mul_assoc]

private theorem pair_unit (x : SpaceB) :
    SimpleNat.natForm (griessNat x : Vnat) VnatVOA.conformalVector =
      (bform x griessIdentityVec : ℂ) := by
  have t := griessNat_form x griessIdentityVec
  rw [griessNat_griessIdentityVec,Submodule.coe_smul,map_smul,smul_eq_mul] at t
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) t

theorem invariant_pair (F : MoonTwo →ₗ[ℂ] MoonTwo →ₗ[ℂ] Vnat)
    (h : ∀ g ∈ Generated.Gmat, ∀ x y,
      F (griessNat (g x)) (griessNat (g y)) = F (griessNat x) (griessNat y)) :
    ∃ A B : Vnat, ∀ x y : MoonTwo, F x y = SimpleNat.natForm x y • A +
      (SimpleNat.natForm x VnatVOA.conformalVector *
        SimpleNat.natForm y VnatVOA.conformalVector) • B := by
  let u := griessIdentityVec
  obtain ⟨A,B,e⟩ := vector_pair
    (fun xy : SpaceB × SpaceB => F (griessNat xy.1) (griessNat xy.2))
    (fun xy => bform xy.1 xy.2) (fun xy => bform xy.1 u * bform xy.2 u)
    (u,u) (by norm_num [u,bform_griessIdentityVec_self]) (by
      intro l
      obtain ⟨a,b,t⟩ := rational_pair (pullPair F l) (fun g hg x y => congrArg l (h g hg x y))
      exact ⟨a,b,fun xy => t xy.1 xy.2⟩)
  have E : F = pairFormula ((1/2 : ℂ) • A) B := by
    apply griessBasisC.ext
    intro i
    apply griessBasisC.ext
    intro j
    rw [griessBasisC_apply,griessBasisC_apply]
    generalize griessBasisQ i = x
    generalize griessBasisQ j = y
    change F (griessNat x) (griessNat y) =
      SimpleNat.natForm (griessNat x : Vnat) (griessNat y : Vnat) • ((1/2 : ℂ) • A) +
      (SimpleNat.natForm (griessNat x : Vnat) VnatVOA.conformalVector *
       SimpleNat.natForm (griessNat y : Vnat) VnatVOA.conformalVector) • B
    rw [griessNat_form,pair_unit,pair_unit,smul_smul,
        show (2 * (bform x y : ℂ)) * (1/2) = (bform x y : ℂ) by ring,
        ← Rat.cast_mul,Rat.cast_smul_eq_qsmul,Rat.cast_smul_eq_qsmul]
    exact e (x,y)
  exact ⟨_,_,fun x y => LinearMap.congr_fun (LinearMap.congr_fun E x) y⟩

#print axioms invariant_pair
end MonsterRoute.Canonical.ZhuTest
