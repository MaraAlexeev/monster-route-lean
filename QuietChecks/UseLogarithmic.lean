import LogExact
import RegularUnit
import CyclicDescent
import GaloisAction
import VOA.Classification.COne.McRaeO5bMain
import VOA.Classification.COne.McRaeO7Main
import VOA.Classification.COne.McRaeM2TensorEvaluation
import VOA.Huang.SchurWeylDLMProofFinGen

/-! Apply the upstream splitting
lemma only to the identity, where rationality is that of the source. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open CategoryTheory CategoryTheory.MonoidalCategory
open VOA VOA.LogTensor VOA.LogTensor.LogModuleCat VOA.LogTensor.Pz VOA.LogTensor.SelfDual
open VOA.C2Rigid.LocalInjective VOA.Classification.COne
open McRaeO3 McRaeO4b McRaeO4c McRaeO5 OppositeTensor OppositeTensor.Grade
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 32000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

theorem evaluation (s : StronglyFinite V) :
    letI := logarithmicMonoidalCategory s.c2Cofinite
    ∀ X : LogModuleCat V, 𝟙 X ≠ 0 → ∃ (Y : LogModuleCat V) (e : X ⊗ Y ⟶ 𝟙_ (LogModuleCat V)), Epi e := by
  let c := s.c2Cofinite
  let mon := logarithmicMonoidalCategory c
  intro X live
  have nt : Nontrivial X := LogRestriction.nontrivial_of_id live
  let Y := LogModuleCat.of (contraLog X.act)
    (finGen_contraLog_of_finGen c X.act X.finiteGeneration)
  let t := tensorEvaluationHom c X.act X.finiteGeneration s.selfDual
  let e : X ⊗ Y ⟶ 𝟙_ (LogModuleCat V) := ⟨t.toLinearMap,t.map_act⟩
  exact ⟨Y,e,LogRestriction.epic e (onto_unit s.simple t
    (tensorEvaluationHom_ne_zero c X.act X.finiteGeneration s.selfDual))⟩

variable (G : Subgroup (Aut V)) (fg : FinGen (orbifold G).adjointRestrict)
    (c : C2Cofinite (orbifoldVOA G))

theorem identity_lift (rat : AdmissiblyRational V) :
    letI := logarithmicMonoidalCategory c
    letI := logarithmicBraidedCategory c
    FixedInput (vObj G fg) (𝟙 _) := by
  let mon := logarithmicMonoidalCategory c
  let braid := logarithmicBraidedCategory c
  intro Z T f hf p q pp qq nat stab looped
  let B := vObj G fg
  let a (X : LogModuleCat (orbifoldVOA G)) :=
    (α_ B B X).inv ≫ mulHom G fg c ▷ X
  have act := isLeftModule_induced (mulHom_one_mul G fg c) (mulHom_assoc G fg c) Z
  have twist := twistData_of G fg c (McRaeO5b.twistedJacobiBridge_holds G fg c)
    _ (a Z) act 1 p (stab _) (by
      rw [autHom_one]
      have e : B ◁ p ≫ monodromy B (B ⊗ Z) ≫ (𝟙 B ▷ (B ⊗ Z)) = B ◁ p := looped
      simpa only [Category.assoc] using
        congrArg (fun t : B ⊗ (B ⊗ Z) ⟶ B ⊗ (B ⊗ Z) => t ≫ a Z) e)
  have sur := LogRestriction.surjective f
  have epi : Epi (B ◁ f) := tensorMorphism_epi c f sur
  obtain ⟨b,h,_,_⟩ := exists_section_of_twistData (p₂ := q) twist (identity_rational rat)
    (fun _ _ => rfl) (B ◁ f)
    (modHom_modes c (a Z) (a T) _ (isModuleHom_induced f))
    (LogRestriction.surjective _) (fun x => congrArg (fun k : B ⊗ Z ⟶ B ⊗ T => k.1 x) nat)
    (fun x => congrArg (fun k : B ⊗ Z ⟶ B ⊗ Z => k.1 x) pp)
    (fun x => congrArg (fun k : B ⊗ T ⟶ B ⊗ T => k.1 x) qq)
  exact ⟨b,h⟩

theorem split_cyclic (g : Aut V) [NeZero (orderOf g)] [Fintype (Subgroup.zpowers g)]
    (fin : IsOfFinOrder g) (s : StronglyRational V)
    (b : StronglyFinite (orbifoldVOA (Subgroup.zpowers g))) :
    McRaeO7.SurjectionsSplit (orbifoldVOA (Subgroup.zpowers g)) := by
  classical
  let H := Subgroup.zpowers g
  let fg := VOA.Huang.SchurWeyl.orbifold_finGen H s.simple
  let c := b.c2Cofinite
  let mon := logarithmicMonoidalCategory c
  let braid := logarithmicBraidedCategory c
  have pre := logarithmic_monoidalPreadditive c
  have lin := logarithmic_monoidalLinear c
  have bal := LogRestriction.balanced (orbifoldVOA H)
  have splitIdem := LogRestriction.complete (orbifoldVOA H)
  let L : ProductObject (vObj H fg) :=
    ⟨unitHom H fg,mulHom H fg c,mulHom_one_mul H fg c,mulHom_mul_one H fg c,
      mulHom_assoc H fg c,mulHom_comm H fg c⟩
  let d := from_group fin (Complex.isPrimitiveRoot_exp _ fin.orderOf_pos.ne') L
    (autHom H fg) (autHom_one H fg) (autHom_comp_mul H fg) (autHom_mul H fg c)
    (counitHom H fg) (unitHom_counitHom H fg) (counitHom_unitHom H fg)
    (coevHom H fg c s.simple) (coevHom_psi H fg c s.simple)
  intro Z T f sur
  have epi := LogRestriction.epic f sur
  apply d.split (identity_lift H fg c s.rational) _ (evaluation b) f
  intro X Y N q _
  exact tensorMorphism_epi c q (LogRestriction.surjective q)

theorem cyclic_regular (g : Aut V) (fin : IsOfFinOrder g) (s : StronglyRational V) :
    AdmissiblyRational (orbifoldVOA (Subgroup.zpowers g)) := by
  classical
  have nz : NeZero (orderOf g) := ⟨fin.orderOf_pos.ne'⟩
  let ft : Fintype (Subgroup.zpowers g) := Fintype.ofEquiv (Fin (orderOf g)) (finEquivZPowers fin)
  have b := strong_copy (Reflection.original g) s.toStronglyFinite
    fin.orderOf_pos (pow_orderOf_eq_one g)
  intro M _ _ N
  exact McRaeO7.admissiblyRational_of_surjectionsSplit b.c2Cofinite (split_cyclic g fin s b) N

#print axioms evaluation
#print axioms identity_lift
#print axioms split_cyclic
#print axioms cyclic_regular
end MonsterRoute.CyclicFinite
end
