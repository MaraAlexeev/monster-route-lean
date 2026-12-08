import ReturnSupport

/-! Normalize induction so the original object is literally the
zero summand. No naturality convention on chosen ordinary models
is needed. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Channels
universe v u w
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type w} [AddCommGroup G] (A : Phases C G) (a : A.Onto)
    (R : Realization W C) (S : Scalars R)

include a in
theorem pointed_returns (X : C) : ∃ T : Returns A, T.obj 0 = X := by
  classical
  let B := fun i : G => if i = 0 then X else A.obj i ⊗ X
  have o : B 0 = X := by simp [B]
  have e (i : G) : Nonempty (A.obj i ⊗ X ≅ B i) := by
    by_cases z : i=0
    · subst i
      rw [o]
      exact ⟨A.unitAt X⟩
    exact ⟨eqToIso (by simp [B,z])⟩
  let f (i j : G) (p : i+j=0) : A.obj i ⊗ B j ≅ B 0 := by
    by_cases z : j=0
    · subst j
      rw [add_zero] at p
      subst i
      exact A.unitAt _
    let _ := A.induced_iso X a i j 0 p
    exact whiskerLeftIso _ (Classical.choice (e j)).symm ≪≫
      asIso (A.induced X i j 0 p) ≪≫ Classical.choice (e 0)
  exact ⟨⟨B,f,by simp [f]⟩,o⟩

include S in
theorem pointed (X : C) (x : HasInverse X) : ∃ F : Orbit A a R, F.obj 0 = X := by
  obtain ⟨T,rfl⟩ := A.pointed_returns a X
  obtain ⟨Y,⟨i⟩⟩ := (show HasInverse (T.obj 0) from x)
  refine ⟨{ obj := T.obj
            unitLike := T.inverse a x
            move := T.move a
            left := ?_
            assoc := T.assoc a
            char := A.character a R S i
            first := (A.inducedOrbit a R S i).first
            add := A.character_add a R S i
            off := ?_ },rfl⟩
  · intro j
    rw [T.left]
    simp only [unitAt,Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom]
    rw [← Category.assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]
  · intro j k l p
    have z := A.loop_induced _ a j k (A.monodromy_spec _ a i j)
    exact S.support _ _ _ _ (swap (transport (T.fromZero a k) (swap z)))

#print axioms pointed
end MonsterRoute.OppositeTensor.Phases
