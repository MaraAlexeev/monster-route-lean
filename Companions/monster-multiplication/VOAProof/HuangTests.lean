import OrdinaryTensor
import VOA.Huang.TensorCatEvaluation

/-! For arbitrary ordinary inputs and targets, the project's unconstrained
functional tests are precisely the supported weight evaluations on the
small real overlap. This includes the whole restricted source object. -/
noncomputable section
namespace MonsterRoute.OppositeTensor.Ordinary.Huang
open VOA VOA.Huang VOA.Huang.MatrixCoeff Channels CategoryTheory
open VOA.Huang.TensorCat (FourPointTest)
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B X Y P Z : Ordinary W}

abbrev obj (A : Ordinary W) := TensorCat.Ordinary.of A.act

theorem supported (Y : Ordinary W) (f : Y.V →ₗ[ℂ] ℂ) (δ : ℂ) :
    ∃ p, SupportedAt Y.act p δ ∧ ∀ y ∈ Y.act.weight δ, p y = f y := by
  classical
  let a := Y.act.weight
  let := DirectSum.IsInternal.chooseDecomposition a Y.act.isInternal
  let c := DirectSum.decomposeLinearEquiv a
  let p := (DirectSum.component ℂ ℂ (fun b => a b) δ).comp c.toLinearMap
  refine ⟨f.comp ((a δ).subtype.comp p),?_,?_⟩
  · intro b ne y m
    have h : p y = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne a m ne)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,h,map_zero,map_zero]
  intro y m
  have h : (p y).val = y := DirectSum.decompose_of_mem_same a m
  exact congrArg f h

variable (i : Arrow A B P) (j : Arrow P X Y) (k : Arrow B X Z) (l : Arrow A Z Y)

/-- Upstream order of the arguments is iterate first, product second. -/
def WeightTest (d : FourPointTest (obj A) (obj B) (obj X) (obj Y)) : Prop :=
    (∑' w : ℂ, d.functional (j.val (w+d.γ-d.δ-1) (i.val (d.α+d.β-w-1) d.x d.y) d.z) *
      (d.coordinate : ℂ)^(w-d.α-d.β)) =
    ∑' w : ℂ, d.functional (l.val (d.α+w-d.δ-1) d.x (k.val (d.β+d.γ-w-1) d.y d.z)) *
      (1+(d.coordinate : ℂ))^(d.δ-d.α-w)

theorem coordinates (d : FourPointTest (obj A) (obj B) (obj X) (obj Y)) :
    WeightTest i j k l d ↔
    complete (fun n => prodCoeff l.val k.val d.functional d.x d.y d.z n
      (d.α+d.β+d.γ-d.δ-2-n)) (1+(d.coordinate:ℂ)) =
    complete (fun n => iterCoeff j.val i.val d.functional d.x d.y d.z n
      (d.α+d.β+d.γ-d.δ-2-n)) d.coordinate := by
  let p : ℂ ≃ ℂ :=
    ⟨fun w => d.α+w-d.δ-1,fun a => a-d.α+d.δ+1,fun _ => by dsimp;ring,fun _ => by dsimp;ring⟩
  let q : ℂ ≃ ℂ :=
    ⟨fun w => d.α+d.β-w-1,fun a => d.α+d.β-a-1,fun _ => by dsimp;ring,fun _ => by dsimp;ring⟩
  unfold complete
  conv_rhs =>
    rw [eq_comm]
    lhs; rw [← q.tsum_eq]
  conv_rhs => rhs; rw [← p.tsum_eq]
  unfold WeightTest
  apply iff_of_eq
  congr 1
  · refine tsum_congr fun w => ?_
    simp only [q,Equiv.coe_fn_mk,iterCoeff]
    rw [show d.α+d.β+d.γ-d.δ-2-(d.α+d.β-w-1) = w+d.γ-d.δ-1 by ring,
      show -(d.α+d.β-w-1)-1 = w-d.α-d.β by ring]
    rfl
  · refine tsum_congr fun w => ?_
    simp only [p,Equiv.coe_fn_mk,prodCoeff]
    rw [show d.α+d.β+d.γ-d.δ-2-(d.α+w-d.δ-1) = d.β+d.γ-w-1 by ring,
      show -(d.α+w-d.δ-1)-1 = d.δ-d.α-w by ring]
    rfl

theorem small_iff :
    Agree i j k l ↔ ∀ d : FourPointTest (obj A) (obj B) (obj X) (obj Y), d.coordinate < 1/2 → WeightTest i j k l d := by
  constructor
  · intro h d hi
    apply (coordinates i j k l d).mpr
    have lo := d.positive
    have e := h d.hx d.hy d.hz d.functional (d.α+d.β+d.γ-d.δ-2)
      (1+d.coordinate) (by linarith) (by linarith)
    rw [Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left] at e
    exact e
  intro h a b x α β γ ha hb hx f σ t lo hi
  let δ := α+β+γ-σ-2
  obtain ⟨p,hp,eq⟩ := supported Y f δ
  let d : FourPointTest (obj A) (obj B) (obj X) (obj Y) :=
    ⟨α,β,γ,δ,a,b,x,p,ha,hb,hx,hp,t-1,by linarith,by linarith⟩
  have e := (coordinates i j k l d).mp (h d (show t-1 < 1/2 by linarith))
  dsimp only [d] at e
  rw [show α+β+γ-δ-2 = σ by dsimp [δ];ring,Complex.ofReal_sub,Complex.ofReal_one,
    show 1+((t:ℂ)-1) = t by ring] at e
  refine Eq.trans ?_ (e.trans ?_)
  · unfold complete
    refine tsum_congr fun n => congrArg (fun c : ℂ => c * _) (eq _ ?_).symm
    have m := FusionTop.mem_weight l.property ha (FusionTop.mem_weight k.property hb hx (σ-n)) n
    rwa [show α+(β+γ-(σ-n)-1)-n-1 = δ by dsimp [δ];ring] at m
  · unfold complete
    refine tsum_congr fun n => congrArg (fun c : ℂ => c * _) (eq _ ?_)
    have m := FusionTop.mem_weight j.property (FusionTop.mem_weight i.property ha hb n) hx (σ-n)
    rwa [show α+β-n-1+γ-(σ-n)-1 = δ by dsimp [δ];ring] at m

#print axioms small_iff
end MonsterRoute.OppositeTensor.Ordinary.Huang
