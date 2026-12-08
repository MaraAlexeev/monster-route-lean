import GradeVacuum
import AlgebraPieces
import Mathlib.CategoryTheory.Idempotents.Basic

/-! Apply the vacuum summand proof to the existing ProductObject and
Pieces. No compatibility of independently chosen tensor products is
assumed. Tensor powers and their contractions come from the actual
horizontal multiplication. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.MonoidalPreadditive CategoryTheory.MonoidalLinear
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Balanced C] {G : Type} [AddCommGroup G] {A : C} {L : ProductObject A}
    (P : Pieces L G) (onto : P.axis.Onto)
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

include onto in
theorem central (a b : G) : loop (P.obj a) (P.obj b) = 𝟙 _ := by
  let m := P.axis.mul a b (a+b) rfl
  let _ : IsIso m := P.axis.strong onto _ _ _ rfl
  change loop (P.axis.obj a) (P.axis.obj b) = 𝟙 _
  apply (cancel_mono m).mp
  unfold m loop
  rw [Category.assoc,P.axis.comm b a _ (add_comm b a) rfl,
    P.axis.comm a b _ rfl (add_comm b a),Category.id_comp]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {n : ℕ} [NeZero n] {ζ : ℂ}

include onto in
omit [NeZero n] [MonoidalLinear ℂ C] [Linear ℂ C] in
theorem central_whole (g : G)
    (total : ∑ k : Fin n, P.get (k.val • g) ≫ P.put (k.val • g) = 𝟙 A) :
    loop (P.obj g) A = 𝟙 _ := by
  have piece (k : G) : (P.obj g ◁ P.put k) ≫ loop (P.obj g) A = P.obj g ◁ P.put k := by
    unfold loop
    rw [braiding_naturality_right_assoc,braiding_naturality_left,← Category.assoc,
      show (β_ (P.obj g) (P.obj k)).hom ≫ (β_ (P.obj k) (P.obj g)).hom = 𝟙 _ from central P onto g k,Category.id_comp]
  have h := congrArg (fun f => P.obj g ◁ f) total
  simp only [whiskerLeft_sum,whiskerLeft_comp,whiskerLeft_id] at h
  calc
    _ = (∑ k : Fin n, (P.obj g ◁ P.get (k.val • g)) ≫ (P.obj g ◁ P.put (k.val • g))) ≫
        loop (P.obj g) A := by rw [h,Category.id_comp]
    _ = _ := by simp only [Preadditive.sum_comp,Category.assoc,piece]; exact h

omit [Balanced C] in
theorem pairing [IsIdempotentComplete C] {H K : C} (i : K ⊗ H ≅ 𝟙_ C)
    (root : IsPrimitiveRoot ζ n) (per : Period H n)
    (eval : ∀ X : C, 𝟙 X ≠ 0 → ∃ (Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), Epi e)
    (W : C) (j : Fin n) (live : part ζ (grade i W) j ≠ 0) :
    ∃ (X Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), Epi e ∧ (grade i X ▷ Y) ≫ e = ζ^j.val • e := by
  let p := part ζ (grade i W) j
  obtain ⟨X,r,q,split,eq⟩ := IsIdempotentComplete.idempotents_split W p
    (square root _ (grade_pow i _ per) j)
  have nz : 𝟙 X ≠ 0 := by
    intro z
    apply live
    change p = 0
    rw [← eq,← Category.comp_id q,z]
    simp
  obtain ⟨Y,e,he⟩ := eval X nz
  have h : grade i X = ζ^j.val • 𝟙 X := by
    have a : r ≫ p = r := by rw [← eq,← Category.assoc,split,Category.id_comp]
    have b : r ≫ grade i W = ζ^j.val • r := by
      have eig : p ≫ grade i W = ζ^j.val • p := eigen root _ (grade_pow i W per) j
      calc
        _ = (r ≫ p) ≫ grade i W := by rw [a]
        _ = _ := by rw [Category.assoc,eig,Linear.comp_smul,a]
    rw [naturality i] at b
    calc
      _ = (grade i X ≫ r) ≫ q := by rw [Category.assoc,split,Category.comp_id]
      _ = _ := by rw [b,Linear.smul_comp,split]
  exact ⟨X,Y,e,he,by rw [h,smul_whiskerRight,id_whiskerRight,Linear.smul_comp,Category.id_comp]⟩

include onto in
theorem horizontal [IsIdempotentComplete C]
    (g : G) (order : n • g = 0) (root : IsPrimitiveRoot ζ n)
    (total : ∑ k : Fin n, P.get (k.val • g) ≫ P.put (k.val • g) = 𝟙 A)
    (fixed : FixedInput A (𝟙 A))
    (preserve : ∀ {Z W : C} (Y : C) (f : Z ⟶ W) [Epi f], Epi (Y ◁ f))
    (eval : ∀ X : C, 𝟙 X ≠ 0 → ∃ (Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), Epi e)
    {Z W : C} (f : Z ⟶ W) [Epi f] : ∃ b, b ≫ f = 𝟙 _ := by
  let i := (β_ (P.obj (-g)) (P.obj g)) ≪≫ P.axis.inverse onto g
  have per := P.axis.period onto g order
  have unit : (P.unit.hom ≫ P.put 0) ≫ P.get 0 ≫ P.unit.inv = 𝟙 _ := by
    rw [Category.assoc,← Category.assoc (P.put 0),P.same,Category.id_comp,Iso.hom_inv_id]
  have step (k : ℕ) : Nonempty (P.obj (k • g) ⊗ P.obj g ≅ P.obj ((k+1) • g)) := by
    let _ := P.axis.strong onto _ _ _ (succ_nsmul g k).symm
    exact ⟨asIso (P.axis.mul _ _ _ (succ_nsmul g k).symm)⟩
  have zero : P.obj ((0:ℕ) • g) ≅ 𝟙_ C := by rw [zero_smul]; exact P.unit.symm
  have lift : NeutralLift i ζ n := neutral_lift i root per _ _ unit (central_whole P onto g total)
    (P := fun k => P.obj (k • g)) zero step
    (fun k => P.put (k.val • g)) (fun k => P.get (k.val • g)) total fixed
  exact vacuum_split i root lift preserve (pairing i root per eval) f

#print axioms horizontal
end MonsterRoute.OppositeTensor.Grade
