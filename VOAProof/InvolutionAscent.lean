import PlusModules
import VOA.Huang.BuhlSpanningMain

/-! C₂ cofiniteness passes back up an involutive extension. The odd
part is an irreducible lowest module, so Buhl's theorem controls its
quotient. -/
noncomputable section
namespace MonsterRoute.Products.FixedCopy
open VOA VOA.VertexOperatorAlgebra Module
open VOA.Huang.FusionC2 VOA.Huang.BuhlSpanning
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    {V : VertexOperatorAlgebra A} {R : VertexOperatorAlgebra C} {g : Aut V}

private theorem finite_range {B : Type} [AddCommGroup B] [Module ℂ B] (S : Submodule ℂ C)
    (finite : FiniteDimensional ℂ (C ⧸ S)) (f : C →ₗ[ℂ] B) (h : S ≤ LinearMap.ker f) :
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

theorem ascend (I : FixedCopy R g) (simple : V.IsSimple) (per : g^2 = 1)
    {d : ℤ} (start : Starts g d) (finite : C2Cofinite R) : C2Cofinite V := by
  let q := mk₂ V
  let f := q ∘ₗ I.j.f
  let t := q ∘ₗ (part g (-1)).subtype
  have hf : FiniteDimensional ℂ (LinearMap.range f) := by
    apply finite_range (O₂ R) finite
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    apply (mk₂_eq_zero_iff V).mpr
    rw [I.j.hom.map_smul]
    exact Submodule.subset_span ⟨_,_,rfl⟩
  let P : LWModule R :=
    { carrier := part g (-1)
      isMod := I.oddModule
      h := (d:ℂ)
      isLow := I.odd_low start
      realized := by
        obtain ⟨x,ox,mx,nx⟩ := start.1
        have m : (⟨x,ox⟩ : part g (-1)) ∈ I.oddModule.weight (d:ℂ) := by
          change x ∈ adjWeight V (d:ℂ)
          rwa [adjWeight_cast]
        intro h
        rw [h,Submodule.mem_bot] at m
        exact nx (congrArg Subtype.val m) }
  have ir : P.IsIrreducibleLW := by
    obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.realized
    exact ⟨⟨x,0,nx⟩,fun S => I.odd_simple simple per S.carrier S.act_mem⟩
  have ht : FiniteDimensional ℂ (LinearMap.range t) := by
    apply finite_range (C2M I.oddModule.toWeakModule)
      (moduleC2Cofinite_of_irreducibleLW finite P ir)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    apply (mk₂_eq_zero_iff V).mpr
    exact Submodule.subset_span ⟨I.j.f a,b.val,rfl⟩
  let S := LinearMap.range f ⊔ LinearMap.range t
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  apply Module.Finite.of_surjective S.subtype
  intro y
  obtain ⟨x,rfl⟩ := mk₂_surjective V y
  obtain ⟨a,ha⟩ := (I.range _).mp (DoubleCover.fixed per x)
  let b : part g (-1) := ⟨DoubleCover.neg g x,mem.mpr (by rw [DoubleCover.anti per,neg_one_smul])⟩
  have eq : f a + t b = q x := by
    change q (I.j.f a) + q (DoubleCover.neg g x) = _
    rw [ha,← map_add,DoubleCover.split]
  exact ⟨⟨_,Submodule.mem_sup.mpr ⟨f a,⟨a,rfl⟩,t b,⟨b,rfl⟩,eq⟩⟩,rfl⟩

#print axioms ascend
end MonsterRoute.Products.FixedCopy
