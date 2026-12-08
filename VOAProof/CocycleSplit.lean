import Mathlib.LinearAlgebra.FreeModule.Basic

/-! A symmetric factor on a free abelian group can be removed by a
change of scale. We allow an arbitrary value at the identity. -/
noncomputable section
namespace MonsterRoute.Canonical

structure SymFactor (G U : Type) [AddCommGroup G] [CommGroup U] where
  f : G → G → U
  sym : ∀ x y, f x y = f y x
  law : ∀ x y z, f x y * f (x+y) z = f y z * f x (y+z)

namespace SymFactor
variable {G U : Type} [AddCommGroup G] [CommGroup U] (d : SymFactor G U)

theorem at_zero (x) : d.f 0 x = d.f 0 0 := by
  have h := d.law 0 0 x
  rw [zero_add,zero_add] at h
  exact (mul_right_cancel h).symm

structure Lift (d : SymFactor G U) where
  pt : G
  scale : U

private theorem ext {x y : d.Lift} (a : x.pt = y.pt) (b : x.scale = y.scale) : x = y := by
  cases x; cases y; congr

instance : Add d.Lift where
  add x y := ⟨x.pt+y.pt,x.scale * y.scale * d.f x.pt y.pt⟩
instance : Zero d.Lift where
  zero := ⟨0,(d.f 0 0)⁻¹⟩
instance : Neg d.Lift where
  neg x := ⟨-x.pt,(d.f 0 0)⁻¹ / (x.scale * d.f (-x.pt) x.pt)⟩
instance : AddCommGroup d.Lift where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    apply d.ext (add_assoc _ _ _)
    change x.scale * y.scale * d.f x.pt y.pt * z.scale * d.f (x.pt+y.pt) z.pt =
      x.scale * (y.scale * z.scale * d.f y.pt z.pt) * d.f x.pt (y.pt+z.pt)
    calc
      _ = x.scale * y.scale * z.scale * (d.f x.pt y.pt * d.f (x.pt+y.pt) z.pt) := by ac_rfl
      _ = _ := by rw [d.law]; ac_rfl
  zero_add x := by
    apply d.ext (zero_add _)
    change (d.f 0 0)⁻¹ * x.scale * d.f 0 x.pt = x.scale
    rw [d.at_zero x.pt,mul_comm _ x.scale,mul_assoc,inv_mul_cancel,mul_one]
  add_zero x := by
    apply d.ext (add_zero _)
    change x.scale * (d.f 0 0)⁻¹ * d.f x.pt 0 = x.scale
    rw [d.sym x.pt 0,d.at_zero x.pt,mul_assoc,inv_mul_cancel,mul_one]
  neg_add_cancel x := by
    apply d.ext (neg_add_cancel _)
    change (d.f 0 0)⁻¹ / (x.scale * d.f (-x.pt) x.pt) * x.scale * d.f (-x.pt) x.pt = _
    rw [mul_assoc,div_mul_cancel]
    rfl
  add_comm x y := by
    apply d.ext (add_comm _ _)
    change x.scale * y.scale * d.f x.pt y.pt = _
    rw [mul_comm x.scale,d.sym]
    rfl

def proj : d.Lift →+ G where
  toFun := Lift.pt
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Lift the basis vectors independently. Freeness extends those choices
to a section whose second coordinate supplies the required scalars. -/
theorem split [Module.Free ℤ G] :
    ∃ a : G → U, ∀ x y, a (x+y) = a x * a y * d.f x y := by
  let b := Module.Free.chooseBasis ℤ G
  let s := b.constr ℤ (fun i => (⟨b i,1⟩ : d.Lift))
  have id : d.proj.toIntLinearMap.comp s = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,show s (b i) = ⟨b i,1⟩ from b.constr_basis ℤ _ i]
    rfl
  have pt (x) : (s x).pt = x := LinearMap.congr_fun id x
  refine ⟨fun x => (s x).scale,fun x y => ?_⟩
  dsimp only
  rw [map_add]
  change (s x).scale * (s y).scale * d.f (s x).pt (s y).pt = _
  rw [pt,pt]

end SymFactor
#print axioms SymFactor.split
end MonsterRoute.Canonical
