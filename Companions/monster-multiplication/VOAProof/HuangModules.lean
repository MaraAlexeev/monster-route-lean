import HuangAgreement
import VOA.Huang.RepPackagingSimples

/-! Use the native abelian category. Epimorphisms split because their
kernels have invariant complements. This applies before positivity. -/
noncomputable section
namespace MonsterRoute.OppositeTensor.Ordinary.Huang
open VOA VOA.Huang VOA.Huang.FusionProduct CategoryTheory
open VOA.Huang.TensorCat.RepPackaging
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}

theorem representative (X : TensorCat.Ordinary W) (s : Simple X) :
    ∃ M : LWModule W, M.IsIrreducibleLW ∧ Nonempty (obj (ofLW M) ≅ X) := by
  have ir := (simple_iff_irreducible X).mp s
  obtain ⟨h,t⟩ := OrdVModule.exists_hasConformalWeight_of_irreducible X.isMod ir
  exact ⟨{ carrier := X.carrier, isMod := X.isMod, h := h,
           realized := t.1, isLow := t.2 }, ir, ⟨Iso.refl X⟩⟩

theorem finite_end (X : TensorCat.Ordinary W) (s : Simple X) :
    FiniteDimensional ℂ (X ⟶ X) := by
  have ir := (simple_iff_irreducible X).mp s
  obtain ⟨h,t⟩ := OrdVModule.exists_hasConformalWeight_of_irreducible X.isMod ir
  let M : LWModule W := { carrier := X.carrier, isMod := X.isMod, h := h,
                          realized := t.1, isLow := t.2 }
  exact finiteDimensional_hom_source M ir X.isMod

theorem section_of_epi (sr : StronglyRational W) {X Y : TensorCat.Ordinary W}
    (f : X ⟶ Y) (hf : Epi f) : ∃ l : Y ⟶ X, l ≫ f = 𝟙 Y := by
  obtain ⟨Q,h⟩ := ordinary_complements sr X (FusionUnit.kerSub f.property)
  let B := TensorCat.Ordinary.of (X.isMod.submodule Q)
  let i : B ⟶ X := ⟨Q.carrier.subtype, fun _ _ _ => rfl⟩
  have bij : Function.Bijective (i ≫ f).val := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      exact Subtype.ext (Submodule.disjoint_def.mp h.disjoint x.val hx x.property)
    · intro y
      obtain ⟨x,rfl⟩ := (epi_iff_surjective f).mp hf y
      have m : x ∈ LinearMap.ker f.val ⊔ Q.carrier := h.sup_eq_top.ge trivial
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp m
      refine ⟨⟨v,hv⟩,?_⟩
      change f.val v = f.val (u+v)
      rw [map_add,LinearMap.mem_ker.mp hu,zero_add]
  let e := isoOfBijective (i ≫ f) bij
  exact ⟨e.inv ≫ i,by rw [Category.assoc];exact e.inv_hom_id⟩

open CategoryTheory.MonoidalCategory in
theorem whisker_epi [MonoidalCategory (TensorCat.Ordinary W)] (sr : StronglyRational W)
    {X Y : TensorCat.Ordinary W} (f : X ⟶ Y) (hf : Epi f) (Z : TensorCat.Ordinary W) :
    Epi (Z ◁ f) := by
  obtain ⟨l,e⟩ := section_of_epi sr f hf
  have h : (Z ◁ l) ≫ (Z ◁ f) = 𝟙 _ := by
    rw [← whiskerLeft_comp,e,whiskerLeft_id]
  constructor
  intro T u v p
  exact (Category.id_comp u).symm.trans (by rw [← h,Category.assoc,p,← Category.assoc,h,Category.id_comp])

#print axioms representative
#print axioms whisker_epi
end MonsterRoute.OppositeTensor.Ordinary.Huang
