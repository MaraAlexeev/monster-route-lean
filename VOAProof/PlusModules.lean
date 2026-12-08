import PlusRelations
import OneIntertwiner

/-! The odd part of an involutive extension is an irreducible ordinary
module of the fixed algebra. Equality of the lowest traces identifies
all its fields. Cyclic rigidity then supplies the missing odd products. -/
noncomputable section
namespace MonsterRoute.Products.FixedCopy
open VOA VOA.VertexOperatorAlgebra Module Fractional
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {R : VertexOperatorAlgebra C}
  {g : Aut V} {z : Aut W} (I : FixedCopy R g) (J : FixedCopy R z)

def restricted : OrdVModule R A where
  YM := V.Y.comp I.j.f
  vacuum_YM := by rw [LinearMap.comp_apply,I.j.hom.map_vacuum,V.vacuum_Y]
  truncation := fun _ _ => V.regularity _ _
  jacobi := by
    intro u v x l m n
    simp only [LinearMap.comp_apply,I.j.hom.map_smul]
    exact V.jacobi _ _ _ _ _ _
  weight := adjWeight V
  isInternal := (adjointModule V).isInternal
  L0_weight := by
    intro a x hx
    rw [LinearMap.comp_apply,I.j.conformal]
    exact (adjointModule V).L0_weight a x hx
  finrank := (adjointModule V).finrank
  boundedBelow := (adjointModule V).boundedBelow

def anti : WeakModule.Submodule' I.restricted.toWeakModule where
  carrier := part g (-1)
  act_mem := by
    intro u i x hx
    have h := multiply (fixed.mpr (I.fx u)) hx i
    rw [one_mul] at h
    exact h

def oddModule : OrdVModule R (part g (-1)) := I.restricted.submodule I.anti

def Starts (g : Aut V) (d : ℤ) : Prop :=
  (∃ x ∈ part g (-1), x ∈ V.grading d ∧ x ≠ 0) ∧
  ∀ i < d, ∀ x ∈ part g (-1), x ∈ V.grading i → x = 0

theorem odd_low {d : ℤ} (start : Starts g d) : IsLowestWeight I.oddModule (d:ℂ) := by
  intro a live
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  change x.val ∈ adjWeight V a at hx
  have ne : x.val ≠ 0 := fun h => nx (Subtype.ext h)
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, (i:ℂ) = a := by
    by_contra! h
    rw [adjWeight_eq_bot V h] at hx
    exact ne hx
  rw [adjWeight_cast] at hx
  have le : d ≤ i := le_of_not_gt (fun h => ne (start.2 _ h _ x.property hx))
  exact ⟨(i-d).toNat,by exact_mod_cast (show i = d + ((i-d).toNat:ℤ) by omega)⟩

theorem odd_simple (simple : V.IsSimple) (per : g^2 = 1)
    (S : Submodule ℂ (part g (-1)))
    (closed : ∀ u i x, x ∈ S → I.oddModule.act u i x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have inc := phase_span simple (by decide) per one_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (one_pow 2)
    x.property (show x.val ≠ 0 from fun e => nx (Subtype.ext e))
    (S.map (part g (-1)).subtype) (by
      intro u hu i
      obtain ⟨v,rfl⟩ := (I.range _).mp (fixed.mp hu)
      exact ⟨_,closed v i x hx,rfl⟩)
  rw [one_mul] at inc
  right
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨v,hv,e⟩ := inc y.property
  exact (show v = y from Subtype.ext e) ▸ hv

theorem has_model {d : ℤ} (simple : V.IsSimple) (per : g^2 = 1) (start : Starts g d) :
    ∃ P : LowestModel R (part g (-1)) (d:ℂ), P.mod = I.oddModule := by
  obtain ⟨x,hx,grade,ne⟩ := start.1
  refine ⟨⟨I.oddModule,I.odd_low start,⟨x,hx⟩,?_,fun e => ne (congrArg Subtype.val e),
    I.odd_simple simple per⟩,rfl⟩
  change x ∈ adjWeight V (d:ℂ)
  rwa [adjWeight_cast]

include I J in
theorem compare_lowest {d : ℤ} (full : relations R (d:ℂ) = ⊤)
    (v : StronglyRational V) (w : StronglyRational W) (per : g^2 = 1) (per' : z^2 = 1)
    (s : Starts g d) (t : Starts z d) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨P,hp⟩ := I.has_model v.simple per s
  obtain ⟨Q,hq⟩ := J.has_model w.simple per' t
  obtain ⟨f,hf⟩ := P.unique full Q
  let F : part g (-1) ≃ₗ[ℂ] part z (-1) := f
  have eq (u i x) : F (I.oddModule.act u i x) = J.oddModule.act u i (F x) := by
    rw [← hp,← hq]
    exact hf u i x
  have nz : (-1:ℂ) ≠ 0 := by norm_num
  let m := (avg g 2 (-1)).codRestrict (part g (-1)) (avg_mem per nz (by norm_num))
  let p := (part z (-1)).subtype.comp (F.toLinearMap.comp m)
  apply I.compare J p _ (fun x _ => (F (m x)).property) _ v w (by decide) per per'
    (IsPrimitiveRoot.neg_one 0 (by decide))
  · intro u i x
    have h : m (V.smul (I.j.f u) i x) = I.oddModule.act u i (m x) :=
      Subtype.ext (avg_act _ _ _ (I.fx u) _ _)
    change (F (m _)).val = _
    rw [h,eq]
    rfl
  · obtain ⟨x,hx,_,ne⟩ := s.1
    refine ⟨x,hx,fun zero => ne ?_⟩
    have h : m x = 0 := F.injective (by rw [map_zero]; exact Subtype.ext zero)
    exact (avg_self (by decide : 0 < 2) nz hx).symm.trans (congrArg Subtype.val h)

#print axioms compare_lowest
end MonsterRoute.Products.FixedCopy
