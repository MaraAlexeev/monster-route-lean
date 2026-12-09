import MirrorOneChannel

/-! Algebraic reduction of a simple iterate. The only two uses of
multiplicity one concern the two arrows on the selected iterate path. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Channels Canonical.Subdivision
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S N : LWModule U}

def Spans (i : Op P Q R) : Prop := ∀ j : Op P Q R, ∃ a : ℂ, j = a • i

def Forced (P Q N : LWModule U) : Prop :=
  ∀ Z : LWModule U, Z.IsIrreducibleLW → ∀ c : Op P Q Z, c ≠ 0 → LWModule.Iso U N Z

theorem one_channel (H : Op N R S) (G : Op P Q N)
    (whereTo : Forced P Q N) (last : Spans H) (first : Spans G) :
    OneChannel (P := P) (Q := Q) (N := N) (R := R) (S := S) H.1 G.1 := by
  intro Z z D C
  by_cases c : C = 0
  · subst C
    refine ⟨0,fun a b u v x => ?_⟩
    change D.1 b 0 x = _
    rw [map_zero,LinearMap.zero_apply,zero_smul]
  obtain ⟨e⟩ := whereTo Z z C c
  let f := e.toLinearEquiv.toLinearMap
  have r : Respects N.isMod Z.isMod f := e.map_act
  have id (T : LWModule U) : Respects T.isMod T.isMod (LinearMap.id) := fun _ _ _ => rfl
  obtain ⟨C',ce⟩ := restrict_arrow C.property (id P) (id Q) r e.toLinearEquiv.injective
    (fun _ _ _ => e.toLinearEquiv.surjective _)
  obtain ⟨D',de⟩ := restrict_arrow D.property r (id R) (id S) Function.injective_id
    (fun _ _ _ => ⟨_,rfl⟩)
  obtain ⟨a,ha⟩ := first C'
  obtain ⟨b,hb⟩ := last D'
  refine ⟨b*a,fun m n u v x => ?_⟩
  have l : f (C'.1 m u v) = C.1 m u v := ce m u v
  have t : D'.1 n (C'.1 m u v) x = D.1 n (f (C'.1 m u v)) x := de n _ x
  rw [← l,← t,ha,hb]
  change b • H.1 n (a • G.1 m u v) x = _
  rw [map_smul,LinearMap.smul_apply,mul_smul]

private theorem same (P : LWModule U) : LWModule.Iso U P P :=
  ⟨⟨LinearEquiv.refl ℂ _,fun _ _ _ => rfl⟩⟩

variable {n : ℕ} [NeZero n] {B : Obj} {L : Label n → LWModule B.V}

omit [NeZero n] in
theorem grid_forced (grid : SplitFusion (U := B) L) (x y : Label n) :
    Forced (L x) (L y) (L (x+y)) := by
  intro Z z C c
  obtain ⟨w,h⟩ := grid.full Z z
  obtain ⟨i,nz⟩ := move_nonzero C c (same _) (same _) h
  have e := grid.fusion x y w i nz
  subst w
  obtain ⟨a⟩ := h
  exact ⟨a.symm⟩

omit [NeZero n] in
theorem grid_spans (lines : Products.Frame.Lines (U := B) L) (x y : Label n)
    (i : Op (L x) (L y) (L (x+y))) (h : i ≠ 0) : Spans i := by
  intro j
  by_cases e : j = 0
  · exact ⟨0,by rw [e,zero_smul]⟩
  obtain ⟨c,t⟩ := lines x y i j h e
  exact ⟨c,t⟩

#print axioms one_channel
#print axioms grid_forced
#print axioms grid_spans
end MonsterRoute.Reflection.Single.Series
end
