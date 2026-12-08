import GaloisPieces
import Mathlib.GroupTheory.OrderOfElement

/-! Reindex the group average and Galois identity on the actual
subgroup of powers. The two group-indexed equations have the form
of LeanVOA's counitHom_unitHom and coevHom_psi. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory Subgroup
namespace MonsterRoute.OppositeTensor.Grade
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {A : C} {ζ : ℂ} {G : Type w} [Group G] {g : G}
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def generator (g : G) : zpowers g := ⟨g,mem_zpowers g⟩

def from_group [NeZero (orderOf g)] [Fintype (zpowers g)] [DecidableEq (zpowers g)]
    (hx : IsOfFinOrder g) (root : IsPrimitiveRoot ζ (orderOf g))
    (L : ProductObject A) (act : zpowers g → End A)
    (one : act 1 = 𝟙 A)
    (mul : ∀ a b, act (a*b) = act b ≫ act a)
    (aut : ∀ a, (act a ⊗ₘ act a) ≫ L.mul = L.mul ≫ act a)
    (r : A ⟶ 𝟙_ C) (unit : L.one ≫ r = 𝟙 _)
    (avg : r ≫ L.one = (Fintype.card (zpowers g):ℂ)⁻¹ • ∑ a, act a)
    (c : 𝟙_ C ⟶ A ⊗ A)
    (delta : ∀ a, c ≫ (𝟙 A ⊗ₘ act a) ≫ L.mul =
      if a = 1 then (Fintype.card (zpowers g):ℂ) • L.one else 0) :
    Cyclic L ζ (orderOf g) := by
  let t := generator g
  have card : Fintype.card (zpowers g) = orderOf g :=
    (Fintype.card_congr (finEquivZPowers hx)).symm.trans (Fintype.card_fin _)
  have ev (k : ℕ) : act (t^k) = act t ^ k := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one]; rfl
    | succ k ih => rw [pow_succ,mul,ih,pow_succ,End.mul_def]
  have enum (k : Fin (orderOf g)) : finEquivZPowers hx k = t^k.val := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    rfl
  have per : t ^ orderOf g = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    exact pow_orderOf_eq_one g
  refine ⟨root,act t,?_,aut t,r,unit,?_,c,?_⟩
  · rw [← ev,per,one]; rfl
  · rw [avg,card,← (finEquivZPowers hx).sum_comp act]
    simp only [enum,ev,part,Fin.val_zero,pow_zero,inv_one,one_pow,one_smul]
    rw [Fin.sum_univ_eq_sum_range (fun k => act t ^ k)]
  intro k lt
  have eq_one : t^k = 1 ↔ k = 0 := by
    refine ⟨fun h => ?_,fun e => by rw [e,pow_zero]⟩
    have e : finEquivZPowers hx ⟨k,lt⟩ = finEquivZPowers hx 0 := by
      rw [enum,enum,Fin.val_zero,pow_zero]
      exact h
    exact congrArg Fin.val ((finEquivZPowers hx).injective e)
  rw [← ev,← id_tensorHom,delta,card,if_congr eq_one rfl rfl]

#print axioms from_group
end MonsterRoute.OppositeTensor.Grade
