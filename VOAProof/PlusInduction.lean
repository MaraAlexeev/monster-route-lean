import CyclicInduction
import RestrictArrow
import PlusRead
import PlusRoute

/-! Only one ordinary model over Leech plus is needed from the
quiet theory. Induction determines whether the twist is trivial
or the inversion, and the former is impossible. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional OppositeTensor
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {Y : Obj} {z : Aut Y.V} (I : FixedCopy leechVOAPlus z)
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {A : Phases C (Fin 2)} {a : A.Onto} {R : Realization leechVOAPlus C}
    {B : Phases.Axis A a R leechVOA}

def ModelsOdd (R : Realization leechVOAPlus C) : Prop :=
  ∃ X : C, ∃ x : HasInverse X, ∃ f : (part z (-1)) ≃ₗ[ℂ] (R.model X x).carrier,
    Channels.Respects I.oddModule (R.model X x).isMod f.toLinearMap

theorem admits_of_model (per : z^2 = 1) (hy : Good Y) (quiet : Y.quiet)
    (L : B.Label leechTheta 2) (base : ∀ u, B.split.put 0 (B.base u) = u.val)
    (S : Scalars R) (model : ModelsOdd I R) : AdmitsHalf I := by
  obtain ⟨X,x,f,act⟩ := model
  obtain ⟨k,lt,M,_,_,T,p,inj,h⟩ := Phases.Axis.induce L plus_cofinite S X x
  have t : leechTheta^k = 1 ∨ leechTheta^k = leechTheta := by
    interval_cases k <;> simp
  have nz : (-1:ℂ) ≠ 0 := by norm_num
  let m := (avg z 2 (-1)).codRestrict (part z (-1)) (avg_mem per nz (by norm_num))
  obtain ⟨y,my,_,ny⟩ := (plus_starts hy quiet I per).1
  refine ⟨_,t,M,_,_,T,⟨⟨p.comp (f.toLinearMap.comp m),?_,y,my,?_⟩⟩⟩
  · intro u i v
    have e : m (Y.V.smul (I.j.f u) i v) = I.oddModule.act u i (m v) :=
      Subtype.ext (avg_act _ _ _ (I.fx u) _ _)
    have q := h u i (f (m v))
    rw [base,mul_comm i] at q
    change p (f.toLinearMap (m _)) = _
    rw [e]
    exact (congrArg p (act u i (m v))).trans q
  · intro eq
    have zero := inj (eq.trans (map_zero p).symm)
    have w : m y = 0 := f.injective (zero.trans (map_zero f).symm)
    exact ny ((avg_self (by decide : 0 < 2) nz my).symm.trans (congrArg Subtype.val w))

/-- This statement concerns the actual Leech inclusion and ordinary
modules of its fixed theory. It does not involve mixed moves. -/
def PlusModels : Prop :=
  ∃ (C : Type 1) (_c : Category.{0} C) (_m : MonoidalCategory C)
    (_b : BraidedCategory C) (_e : Balanced C)
    (R : Realization leechVOAPlus C) (_s : Scalars R)
    (A : Phases C (Fin 2)) (a : A.Onto) (B : Phases.Axis A a R leechVOA),
    Nonempty (B.Label leechTheta 2) ∧ (∀ u, B.split.put 0 (B.base u) = u.val) ∧
    ∀ {Y : Obj}, Good Y → Y.quiet → ∀ {z : Aut Y.V}, z^2 = 1 →
      ∀ I : FixedCopy leechVOAPlus z, ModelsOdd I R

include I in
theorem plus_from_models (m : PlusModels) (hy : Good Y) (quiet : Y.quiet) (per : z^2 = 1) :
    point Y = moonPoint := by
  obtain ⟨C,_,_,_,_,R,S,A,a,B,⟨L⟩,base,h⟩ := m
  exact identify_half I hy quiet per (admits_of_model I per hy quiet L base S (h hy quiet per I))

#print axioms admits_of_model
#print axioms plus_from_models
end MonsterRoute.Canonical
