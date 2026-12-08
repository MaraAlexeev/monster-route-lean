import GaloisProjection
import GradeHorizontal
import Mathlib.Data.ZMod.Defs

/-! A normalized cyclic Galois arrow produces the actual horizontal
pieces, their unit and all opposite sections. The final theorem uses
the identity fixed-input lift alone. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalLinear
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {A : C} {n : ℕ} [NeZero n] {ζ : ℂ}
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

omit [NeZero n] in
private theorem add (root : IsPrimitiveRoot ζ n) (a b : Fin n) :
    ζ^(a+b).val = ζ^a.val * ζ^b.val := by
  rw [Fin.val_add,← pow_eq_pow_mod _ root.pow_eq_one,pow_add]

/-- The identities of O3, averaging and O4b, written on a single object. -/
structure Cyclic (L : ProductObject A) (ζ : ℂ) (n : ℕ) [NeZero n] where
  root : IsPrimitiveRoot ζ n
  t : End A
  per : t^n = 1
  aut : (t ⊗ₘ t) ≫ L.mul = L.mul ≫ t
  r : A ⟶ 𝟙_ C
  unit : L.one ≫ r = 𝟙 _
  avg : r ≫ L.one = part ζ t (0 : Fin n)
  c : 𝟙_ C ⟶ A ⊗ A
  law : ∀ k : ℕ, k < n → c ≫ (A ◁ (t^k : End A)) ≫ L.mul =
    if k = 0 then (n:ℂ) • L.one else 0

namespace Cyclic
variable {L : ProductObject A} (D : Cyclic L ζ n)

theorem opposite (i j : Fin n) (sum : i+j=0) :
    D.c ≫ (part ζ D.t i ⊗ₘ part ζ D.t j) ≫ L.mul = L.one := by
  have h : (ζ^i.val)⁻¹ = ζ^j.val := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_comm,← add D.root,sum,Fin.val_zero,pow_zero]
  have a := D.aut
  rw [tensorHom_def,Category.assoc] at a
  rw [tensorHom_def,Category.assoc,move_to_zero D.root D.t D.per L.mul a i j h,
    ← Category.assoc (A ◁ _),← Category.assoc D.c,delta D.t _ _ _ D.law,
    ← D.avg,← Category.assoc,D.unit,Category.id_comp]

include D in
theorem pieces [IsIdempotentComplete C] :
    ∃ P : Pieces L (Fin n),
      (∑ j, P.get j ≫ P.put j) = 𝟙 A ∧
      ∀ i j (q : i+j=0), ∃ s, s ≫ P.axis.eval i j q = 𝟙 _ := by
  choose X put get same proj using fun j : Fin n =>
    IsIdempotentComplete.idempotents_split A (part ζ D.t j) (square D.root D.t D.per j)
  have eig (j : Fin n) : put j ≫ D.t = ζ^j.val • put j := by
    have a : put j ≫ part ζ D.t j = put j := by
      rw [← proj,← Category.assoc,same,Category.id_comp]
    calc
      _ = (put j ≫ part ζ D.t j) ≫ D.t := by rw [a]
      _ = _ := by rw [Category.assoc,eigen D.root _ D.per,Linear.comp_smul,a]
  have e : D.r ≫ L.one = get 0 ≫ put 0 := D.avg.trans (proj 0).symm
  let base : 𝟙_ C ≅ X 0 :=
    { hom := L.one ≫ get 0
      inv := put 0 ≫ D.r
      hom_inv_id := by
        rw [Category.assoc,← Category.assoc (get 0),← e,← Category.assoc,
          ← Category.assoc,D.unit,Category.id_comp,D.unit]
      inv_hom_id := by
        rw [Category.assoc,← Category.assoc D.r,e,← Category.assoc,
          ← Category.assoc,same,Category.id_comp,same] }
  let P : Pieces L (Fin n) :=
    { obj := X
      put := put
      get := get
      same := same
      unit := base
      base := by
        change (L.one ≫ get 0) ≫ put 0 = L.one
        rw [Category.assoc,← e,← Category.assoc,D.unit,Category.id_comp]
      closed := by
        rintro i j _ rfl
        rw [proj,← Category.assoc]
        apply fixed_part D.root
        rw [Category.assoc,← D.aut,tensorHom_comp_tensorHom_assoc,eig,eig,
          tensorHom_def,smul_whiskerRight,whiskerLeft_smul,Linear.smul_comp,
          Linear.comp_smul,Linear.smul_comp,Linear.smul_comp,smul_smul,add D.root,← tensorHom_def] }
  refine ⟨P,?_,?_⟩
  · change (∑ j, get j ≫ put j) = 𝟙 A
    simp_rw [proj]
    exact total D.root D.t
  intro i j q
  refine ⟨D.c ≫ (get i ⊗ₘ get j),?_⟩
  change (D.c ≫ (get i ⊗ₘ get j)) ≫
    ((put i ⊗ₘ put j) ≫ L.mul ≫ get 0) ≫ put 0 ≫ D.r = 𝟙 _
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc,proj,proj,← Category.assoc (get 0),← e,
    Category.assoc D.r,D.unit,Category.comp_id,
    ← Category.assoc (part ζ D.t i ⊗ₘ part ζ D.t j),← Category.assoc D.c,D.opposite i j q,D.unit]

open scoped Fin.CommRing in
include D in
theorem split [IsIdempotentComplete C] [Balanced C]
    (fixed : FixedInput A (𝟙 A))
    (preserve : ∀ {Z W : C} (Y : C) (f : Z ⟶ W) [Epi f], Epi (Y ◁ f))
    (eval : ∀ X : C, 𝟙 X ≠ 0 → ∃ (Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), Epi e)
    {Z W : C} (f : Z ⟶ W) [Epi f] : ∃ b, b ≫ f = 𝟙 _ := by
  obtain ⟨P,all,sections⟩ := D.pieces
  have onto : P.axis.Onto := by
    intro i j q
    obtain ⟨s,eq⟩ := sections i j q
    have ep : Epi (P.axis.eval i j q) := by
      constructor
      intro T a b h
      have t := congrArg (fun u => s ≫ u) h
      simpa only [← Category.assoc,eq,Category.id_comp] using t
    exact ⟨ep,fun Y => preserve Y _⟩
  have scale (k : ℕ) : k • (1 : Fin n) = (k : Fin n) := by rw [nsmul_eq_mul,mul_one]
  exact horizontal (n := n) P onto (1 : Fin n) (by rw [scale,Fin.natCast_self]) D.root
    (by
      refine Eq.trans (Finset.sum_congr rfl ?_) all
      intro k _
      have e : k.val • (1 : Fin n) = k := (scale k.val).trans (Fin.cast_val_eq_self k)
      rw [e])
    fixed preserve eval f

#print axioms pieces
#print axioms split
end Cyclic
end MonsterRoute.OppositeTensor.Grade
