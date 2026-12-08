import LeechInput

/-! The same ordinary comparison input at period two gives the
Leech-plus step. It suffices to present the two existing extensions. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {R : Realization leechVOAPlus C} {A : Phases C (ZMod 2)} {a : A.Onto}
    {Y : Obj} {z : Aut Y.V} (I : FixedCopy leechVOAPlus z)

private theorem sign_root : Fractional.root 2 = -1 := by
  have p := Fractional.primitive (by decide : 0 < 2)
  exact (sq_eq_one_iff.mp p.pow_eq_one).resolve_left (by
    simpa using p.pow_ne_one_of_pos_of_lt (by decide : 1 ≠ 0) (by decide))

theorem model_sign (B : Phases.Axis A a R Y.V) (m : B.Marked z)
    (base : ∀ u, B.split.put 0 (B.base u) = I.j.f u) : ModelsOdd I R := by
  let f := (B.split.put 1).codRestrict (part z (-1)) (fun x => by
    simpa [sign_root,show (1:ZMod 2).val = 1 by decide] using m.2 1 x)
  have inj : Function.Injective f := by
    intro x y e
    have h := congrArg (B.split.get 1) (congrArg Subtype.val e)
    exact (B.split.same 1 x).symm.trans (h.trans (B.split.same 1 y))
  have onto : Function.Surjective f := by
    intro y
    have e : B.split.put 0 (B.split.get 0 y.val) + B.split.put 1 (B.split.get 1 y.val) = y.val :=
      (Fin.sum_univ_two _).symm.trans (B.split.total _)
    have u := mem.mp (m.2 0 (B.split.get 0 y.val))
    have v := mem.mp (m.2 1 (B.split.get 1 y.val))
    have w := mem.mp y.property
    simp [sign_root,show (1:ZMod 2).val = 1 by decide] at u v w
    have h := congrArg z e
    rw [map_add,u,v,w] at h
    refine ⟨B.split.get 1 y.val,Subtype.ext ?_⟩
    change B.split.put 1 (B.split.get 1 y.val) = _
    apply smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
    dsimp only
    rw [two_smul,two_smul]
    have d := congrArg₂ (fun a b : Y.A => a-b) e h
    rw [sub_neg_eq_add] at d
    exact Eq.trans (by abel) d
  let E := LinearEquiv.ofBijective f ⟨inj,onto⟩
  refine ⟨A.obj 1,A.invertible a 1,E.symm,?_⟩
  intro u k x
  apply E.injective
  change E (E.symm _) = E ((A.row a R 1).isMod.act u k (E.symm x))
  rw [E.apply_symm_apply]
  apply Subtype.ext
  change Y.V.smul (I.j.f u) k x.val = B.split.put 1 ((A.row a R 1).isMod.act u k _)
  rw [← B.old_action,base,show B.split.put 1 (E.symm x) = x.val from congrArg Subtype.val (E.apply_symm_apply x)]

theorem plus_models (input : OrdinaryInput leechVOAPlus 2) : PlusModels := by
  obtain ⟨C,_,_,_,_,_,R,S,K,s,_,_,models⟩ := input
  obtain ⟨A,a,B,m,b,_⟩ := models _ leech_good _ inversion_cyclic.2.1 (Reflection.original leechTheta)
  refine ⟨C,_,_,_,_,R,s,A,a,B,⟨⟨by decide,1,by decide,fun i => i.val,by decide,m.2⟩⟩,b,?_⟩
  intro Y hy quiet z sq I
  obtain ⟨x,h,_,nx⟩ := (plus_starts hy quiet I sq).1
  have ne : z ≠ 1 := by
    rintro rfl
    have e := mem.mp h
    rw [Aut.one_apply,neg_one_smul] at e
    exact nx (by simpa using (show (2:ℂ) • x = 0 by rw [two_smul,add_eq_zero_iff_eq_neg];exact e))
  have o : orderOf z=2 := orderOf_eq_prime sq ne
  obtain ⟨P,p,Z,t,u,_⟩ := models Y hy z o I
  exact model_sign I Z t u

#print axioms plus_models
end MonsterRoute.Canonical.Quartic
