import Membership
import VOA.Moonshine.SigmaExistZhu
import VOA.Huang.BuhlSpanningMain

/-! Simplicity of Moonshine forces irreducibility of the twisted
summand over the fixed algebra. Project single products onto that
summand. Buhl's theorem then controls its C₂ quotient. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.SigmaExist
open VOA.Huang.FusionC2 VOA.Huang.BuhlSpanning

def twistedLowest : LWModule leechVOAPlus where
  carrier := TP
  isMod := plusModule
  h := 2
  isLow := isLowestWeight_plus
  realized := by
    intro h
    have d := finrank_plusModule_weight_two
    rw [h,finrank_bot] at d
    norm_num at d

theorem twisted_irreducible : twistedLowest.IsIrreducibleLW := by
  obtain ⟨b,_,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot twistedLowest.realized
  refine ⟨⟨b,0,ne⟩,?_⟩
  intro U
  change WeakModule.Submodule' plusModule.toWeakModule at U
  by_cases z : U.carrier = ⊥
  · exact .inl z
  right
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  let S := modeSpan (adjointWeakModule VnatVOA) {(0,a)}
  have top : S = ⊤ := by
    refine (VnatVOA_isSimple.2 S (fun u v n hv => act_mem_modeSpan _ _ u n hv)).resolve_left ?_
    intro h
    have m : ((0,a) : Vnat) ∈ S := subset_modeSpan _ _ rfl
    rw [h,Submodule.mem_bot] at m
    exact na (congrArg Prod.snd m)
  have proj : S ≤ U.carrier.comap (LinearMap.snd ℂ SkewVP TP) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,n,t,ht,rfl⟩
    obtain rfl : t = (0,a) := ht
    change (mode (VnatAxioms.YN u) n (0,a)).2 ∈ U.carrier
    rw [VnatAxioms.mode_YN]
    simp only [map_zero,zero_add]
    exact U.act_mem u.1 n ha
  apply eq_top_iff.mpr
  intro x _
  exact proj (show ((0,x) : Vnat) ∈ S by rw [top]; trivial)

private theorem finite_image {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (S : Submodule ℂ A)
    (finite : FiniteDimensional ℂ (A ⧸ S)) (f : A →ₗ[ℂ] B) (h : S ≤ LinearMap.ker f) :
    FiniteDimensional ℂ (LinearMap.range f) := by
  have e : LinearMap.range (S.liftQ f h) = LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := S.mkQ_surjective x
      exact ⟨z,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨S.mkQ x,rfl⟩
  rw [← e]
  infer_instance

theorem moon_of_fixed (finite : C2Cofinite leechVOAPlus) : C2Cofinite VnatVOA := by
  let q := mk₂ VnatVOA
  let f := q ∘ₗ LinearMap.inl ℂ SkewVP TP
  let t := q ∘ₗ LinearMap.inr ℂ SkewVP TP
  have hf : FiniteDimensional ℂ (LinearMap.range f) := by
    apply finite_image (O₂ leechVOAPlus) finite
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    apply (mk₂_eq_zero_iff VnatVOA).mpr
    refine Submodule.subset_span ⟨(a,0),(b,0),?_⟩
    rw [VnatVOA_smul_inl,map_zero]
    rfl
  have ht : FiniteDimensional ℂ (LinearMap.range t) := by
    apply finite_image (C2M plusModule.toWeakModule)
      (moduleC2Cofinite_of_irreducibleLW finite twistedLowest twisted_irreducible)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    apply (mk₂_eq_zero_iff VnatVOA).mpr
    refine Submodule.subset_span ⟨(a,0),(0,b),?_⟩
    rw [VnatVOA_smul_inl,PreVertexAlgebra.smul_zero_right]
    rfl
  let S := LinearMap.range f ⊔ LinearMap.range t
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  apply Module.Finite.of_surjective S.subtype
  intro y
  obtain ⟨⟨a,b⟩,rfl⟩ := mk₂_surjective VnatVOA y
  have eq : f a + t b = q (a,b) := by
    change q (a,0) + q (0,b) = _
    rw [← map_add]
    simp
  exact ⟨⟨_,Submodule.mem_sup.mpr ⟨f a,⟨a,rfl⟩,t b,⟨b,rfl⟩,eq⟩⟩,rfl⟩

#print axioms twisted_irreducible
#print axioms moon_of_fixed
end MonsterRoute.Canonical
