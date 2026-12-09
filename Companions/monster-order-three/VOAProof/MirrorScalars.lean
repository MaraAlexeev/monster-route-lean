import CocycleSplit
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Remove the scalar ambiguity of products on an arbitrary abelian
support. The complex units are divisible, so the abelian extension
of the support by those units admits a retraction to its kernel. -/
noncomputable section
namespace MonsterRoute.Canonical.SymFactor
variable {G : Type} [AddCommGroup G] (d : SymFactor G ℂˣ)

@[instance_reducible] private def divNat : DivisibleBy (Additive ℂˣ) ℕ :=
  divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have nz : z ≠ 0 := fun eq => a.toMul.ne_zero (by rw [← h,eq,zero_pow hn])
    let b := Units.mk0 z nz
    refine ⟨Additive.ofMul b,?_⟩
    apply Additive.toMul.injective
    change b^n = a.toMul
    exact Units.ext (by simpa [b] using h))

def kernel : Additive ℂˣ →+ d.Lift where
  toFun u := ⟨0,u.toMul * (d.f 0 0)⁻¹⟩
  map_zero' := by
    change (⟨0,1 * (d.f 0 0)⁻¹⟩ : d.Lift) = _
    rw [one_mul]
    rfl
  map_add' x y := by
    change (⟨0,x.toMul * y.toMul * (d.f 0 0)⁻¹⟩ : d.Lift) =
      ⟨0+0,x.toMul * (d.f 0 0)⁻¹ * (y.toMul * (d.f 0 0)⁻¹) * d.f 0 0⟩
    rw [zero_add,mul_assoc _ (y.toMul * _),mul_assoc y.toMul,inv_mul_cancel,mul_one]
    congr 1
    ac_rfl

theorem complex_split : ∃ a : G → ℂˣ, ∀ x y, a (x+y) = a x * a y * d.f x y := by
  let : DivisibleBy (Additive ℂˣ) ℕ := divNat
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have inj : Function.Injective d.kernel := by
    intro u v e
    exact Additive.toMul.injective (mul_right_cancel (congrArg Lift.scale e))
  obtain ⟨r,hr⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    d.kernel inj (AddMonoidHom.id _)
  let s (x : G) : d.Lift := ⟨x,1⟩
  refine ⟨fun x => (r (s x)).toMul⁻¹,fun x y => ?_⟩
  have e : s x + s y = d.kernel (Additive.ofMul (d.f x y)) + s (x+y) := by
    change (⟨x+y,1*1*d.f x y⟩ : d.Lift) =
      ⟨0+(x+y),d.f x y*(d.f 0 0)⁻¹*1*d.f 0 (x+y)⟩
    rw [zero_add,d.at_zero (x+y),one_mul,one_mul,mul_one,mul_assoc,inv_mul_cancel,mul_one]
  have h := congrArg r e
  rw [map_add,map_add,show r (d.kernel _) = _ from DFunLike.congr_fun hr _] at h
  have t : (r (s x)).toMul * (r (s y)).toMul = d.f x y * (r (s (x+y))).toMul :=
    congrArg Additive.toMul h
  rw [← mul_inv,t,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

#print axioms complex_split
end MonsterRoute.Canonical.SymFactor
end
