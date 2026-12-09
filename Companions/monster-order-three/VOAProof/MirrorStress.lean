import MirrorState
import VOA.Moonshine.VnatAxiomsVir

/-! The stress relations add across the tensor factors. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Analytic.Line
open VOA Module Canonical.Subdivision TensorProduct Gluing
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A P Q : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

def central (c : ℂ) (a b : ℤ) : ℂ := if a+b = 0 then ((a:ℂ)^3-a)/12*c else 0

theorem relation {V : VertexOperatorAlgebra A} (T : OrdVModule V P) (a b : ℤ) (x : P) :
    let F := fun i : ℤ => mode (T.YM V.conformalVector) (i+1)
    F a (F b x) - F b (F a x) =
      ((a:ℂ)-b) • F (a+b) x + central V.centralCharge a b • x := by
  have e := LinearMap.congr_fun (Moonshine.VnatAxioms.module_virasoro T.toWeakModule a b) x
  dsimp only
  rw [Ring.lie_def,LinearMap.sub_apply,End.mul_apply,End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply] at e
  by_cases t : a+b = 0 <;> simpa [central,t] using e

theorem combine (f : P →ₗ[ℂ] Q →ₗ[ℂ] A) (T : ℤ → End ℂ A)
    (B : ℤ → End ℂ P) (C : ℤ → End ℂ Q)
    (act : ∀ k x y, T k (f x y) = f (B k x) y + f x (C k y))
    (a b : ℤ) (c d : ℂ) (u : P) (v : Q)
    (l : B a (B b u) - B b (B a u) = ((a:ℂ)-b) • B (a+b) u + central c a b • u)
    (r : C a (C b v) - C b (C a v) = ((a:ℂ)-b) • C (a+b) v + central d a b • v) :
    T a (T b (f u v)) - T b (T a (f u v)) =
      ((a:ℂ)-b) • T (a+b) (f u v) + central (c+d) a b • f u v := by
  have e := congrArg (fun z => f z v) l
  have h := congrArg (f u) r
  have q : central (c+d) a b = central c a b + central d a b := by
    simp [central,mul_add,ite_add_ite]
  simp only [map_sub,map_smul,map_add,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply] at e h
  rw [act,act,map_add,map_add,act,act,act,act,act,q]
  linear_combination (norm := module) e+h

variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    (D : Line n A)

theorem virasoro (B : Packet (family (U := U) L 0) A)
    (f : U.A →ₗ[ℂ] A) (g : Lattice.Lat n →ₗ[ℂ] A)
    (r : Restriction (U := U) L 0 B (fun u => mode (D.Y (f u))) (fun b => mode (D.Y (g b))))
    {ω : A} (split : ω = f U.V.conformalVector + g (rankOne n).conformalVector) :
    D.Vir ω (U.V.centralCharge + (rankOne n).centralCharge) := by
  intro a b
  let c := U.V.centralCharge + (rankOne n).centralCharge
  let F := (D.stress ω a).comp (D.stress ω b) - (D.stress ω b).comp (D.stress ω a) -
    ((a:ℂ)-b) • D.stress ω (a+b) - central c a b • LinearMap.id
  have zero (x) : F x = 0 := by
    refine B.by_tensor (fun y => F y = 0) (map_zero F)
      (fun _ _ p q => by rw [map_add,p,q,add_zero]) ?_ x
    intro i u v
    let X := (block (U := U) L 0 i).isMod
    let Y := Grades.lat (fun j : ZMod n => 0+2*j.val) i
    let put := (TensorProduct.mk ℂ (family (U := U) L 0 i) (Lattice.Lat n)).compr₂ (B.inc i)
    let left := fun k : ℤ => mode (X.YM U.V.conformalVector) (k+1)
    let right := fun k : ℤ => mode (Y.YM (rankOne n).conformalVector) (k+1)
    have act (k x y) : D.stress ω k (put x y) = put (left k x) y + put x (right k y) := by
      rw [split]
      exact (show D.stress (f U.V.conformalVector + g (rankOne n).conformalVector) k (put x y) =
        mode (D.Y (f U.V.conformalVector)) (k+1) (put x y) +
        mode (D.Y (g (rankOne n).conformalVector)) (k+1) (put x y) by
          unfold stress
          rw [map_add]
          rfl).trans (congrArg₂ (· + ·) (r.left i _ _ x y).symm (r.right i _ _ x y))
    have e := combine put (D.stress ω) left right act a b _ _ u v
      (relation X a b u) (relation Y a b v)
    simp only [F,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply]
    exact sub_eq_zero.mpr ((sub_eq_iff_eq_add').mpr e)
  apply LinearMap.ext
  intro x
  have h := zero x
  simp only [F,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply] at h
  have e := sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)
  rw [Ring.lie_def,LinearMap.sub_apply,End.mul_apply,End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply]
  by_cases t : a+b = 0 <;> simpa [central,t,c] using e

#print axioms virasoro
end MonsterRoute.Reflection.Single.Analytic.Line
end
