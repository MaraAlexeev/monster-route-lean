import HalfInterpolation

/-! Recover a field from scalar functions. To test a product of two
fields, expand the outer scalar functional on the finite target grade
of the inner mode. The result is a finite linear combination of the
same one-step data. There is no independently chosen two-step action. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]

structure Probes (I M : Type) [AddCommGroup M] [Module ℂ M] where
  p : I → Dual ℂ M
  sep : ∀ x, (∀ i, p i x = 0) → x = 0

namespace Probes
variable (P : Probes I M) (S : Submodule ℂ M) [FiniteDimensional ℂ S]

theorem ext {x y : M} (h : ∀ i, P.p i x = P.p i y) : x = y :=
  sub_eq_zero.mp (P.sep _ (fun i => by rw [map_sub,h,sub_self]))

theorem spans : Function.Surjective
    (Finsupp.linearCombination ℂ (fun i => (P.p i).comp S.subtype)) := by
  rw [← LinearMap.range_eq_top,← Submodule.dualAnnihilator_eq_bot_iff]
  apply bot_unique
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S).surjective f
  have nz : x.val = 0 := P.sep _ (fun i => by
    have e : (Module.evalEquiv ℂ S x) ((P.p i).comp S.subtype) = 0 :=
      hf _ ⟨Finsupp.single i 1,by simp⟩
    simpa using e)
  rw [show x = 0 from Subtype.ext nz,map_zero]
  exact Submodule.zero_mem _

def expand (f : Dual ℂ M) : I →₀ ℂ :=
  Classical.choose (P.spans S (f.comp S.subtype))

def contract (f : Dual ℂ M) (y : I → ℂ) : ℂ :=
  Finsupp.linearCombination ℂ y (P.expand S f)

theorem contract_eq (f : Dual ℂ M) {x : M} (hx : x ∈ S) :
    P.contract S f (fun i => P.p i x) = f x := by
  have e : Finsupp.linearCombination ℂ (fun i => (P.p i).comp S.subtype) (P.expand S f) =
      f.comp S.subtype := Classical.choose_spec (P.spans S (f.comp S.subtype))
  have t := LinearMap.congr_fun e (⟨x,hx⟩ : S)
  simpa [contract,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply] using t

end Probes

/-- A response gives only the scalar seen by a terminal probe.
For homogeneous arguments the finite target can be the shifted grade.
For general arguments it can be a finite sum of grades. -/
structure Responses (P : Probes I M) (A : Type) [AddCommGroup A] [Module ℂ A] where
  value : A → ℤ → M → I → ℂ
  add_u : ∀ u v k x i, value (u+v) k x i = value u k x i + value v k x i
  mul_u : ∀ a u k x i, value (a • u) k x i = (a:ℂ) * value u k x i
  add_x : ∀ u k x y i, value u k (x+y) i = value u k x i + value u k y i
  mul_x : ∀ a u k x i, value u k (a • x) i = (a:ℂ) * value u k x i
  target : A → ℤ → M → Submodule ℂ M
  finite : ∀ u k x, FiniteDimensional ℂ (target u k x)
  fits : ∀ u k x, Fits (fun i => (P.p i).comp (target u k x).subtype) (value u k x)

namespace Responses
variable {P : Probes I M} (R : Responses P A)

def read (u : A) (k : ℤ) (i : I) : Dual ℂ M where
  toFun x := R.value u k x i
  map_add' := fun _ _ => R.add_x _ _ _ _ _
  map_smul' := fun _ _ => R.mul_x _ _ _ _ _

def twice (u : A) (k : ℤ) (v : A) (m : ℤ) (x : M) (i : I) : ℂ :=
  letI := R.finite v m x
  P.contract (R.target v m x) (R.read u k i) (R.value v m x)

theorem realises (u k x) : ∃ y, y ∈ R.target u k x ∧ ∀ i, P.p i y = R.value u k x i := by
  let := R.finite u k x
  exact (on_grade P.p P.sep _ _ (R.fits u k x)).exists

def recover (u k x) := Classical.choose (R.realises u k x)

theorem read_back (u k x i) : P.p i (R.recover u k x) = R.value u k x i :=
  (Classical.choose_spec (R.realises u k x)).2 i

def field : A →ₗ[ℂ] ℤ → End ℂ M where
  toFun u k := {
    toFun := R.recover u k
    map_add' := fun x y => P.ext fun i => by rw [map_add,R.read_back,R.read_back,R.read_back,R.add_x]
    map_smul' := fun a x => P.ext fun i => by
      rw [RingHom.id_apply,map_smul,R.read_back,R.read_back,R.mul_x,smul_eq_mul] }
  map_add' := by
    intro u v
    funext k
    apply LinearMap.ext
    intro x
    change R.recover (u+v) k x = R.recover u k x + R.recover v k x
    exact P.ext fun i => by rw [map_add,R.read_back,R.read_back,R.read_back,R.add_u]
  map_smul' := by
    intro a u
    funext k
    apply LinearMap.ext
    intro x
    change R.recover (a • u) k x = a • R.recover u k x
    exact P.ext fun i => by rw [map_smul,R.read_back,R.read_back,R.mul_u,smul_eq_mul]

theorem single (u k x i) : P.p i (R.field u k x) = R.value u k x i := R.read_back u k x i

theorem double (u k v m x i) :
    P.p i (R.field u k (R.field v m x)) = R.twice u k v m x i := by
  let := R.finite v m x
  have t := P.contract_eq (R.target v m x) (R.read u k i)
    (x := R.field v m x) (Classical.choose_spec (R.realises v m x)).1
  simp_rw [R.single] at t
  rw [R.single]
  exact t.symm

#print axioms double
end Responses
end MonsterRoute.Fractional.Column
