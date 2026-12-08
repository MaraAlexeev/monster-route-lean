import CurrentField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Graded transposes before constructing the mixed multiplication.
Only the old Virasoro adjoints and nondegeneracy of the form enter. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA Module
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {T : End ℂ A}
    {vac : A} {U : Set (FormalDist (End ℂ A))} {C : Stress U vac T}

structure Pairing (C : Stress U vac T) where
  B : A →ₗ[ℂ] Dual ℂ A
  sym : ∀ x y, B x y = B y x
  detects : ∀ x, (∀ y, B x y = 0) → x = 0
  vir : ∀ m x y, B (C.L m x) y = B x (C.L (-m) y)

namespace Pairing
variable (P : Pairing C)

theorem ext {x y} (h : ∀ z, P.B x z = P.B y z) : x = y :=
  sub_eq_zero.mp (P.detects _ (fun z => by rw [map_sub,LinearMap.sub_apply,h,sub_self]))

theorem orth {d e : ℤ} (ne : d ≠ e) {x y} (m : x ∈ C.grade d) (n : y ∈ C.grade e) :
    P.B x y = 0 := by
  have z := P.vir 0 x y
  rw [neg_zero,Stress.L,zero_add,(C.weight _ _).mp m,(C.weight _ _).mp n,
    map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at z
  exact (smul_eq_zero.mp (show ((d:ℂ)-e) • P.B x y = 0 by rw [smul_eq_mul,sub_mul,z,sub_self])).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast ne))

theorem represent (d : ℤ) (f : Dual ℂ (C.grade d)) :
    ∃ x ∈ C.grade d, ∀ y : C.grade d, P.B x y.val = f y := by
  let _ := C.finite d
  let s := (C.grade d).subtype
  let p := P.B.compl₁₂ s s
  have inj : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x m
    apply Subtype.ext
    apply P.detects
    intro y
    have g : y ∈ ⨆ i, C.grade i := by rw [C.internal.submodule_iSup_eq_top];trivial
    refine Submodule.iSup_induction C.grade (motive := fun y => P.B x.val y = 0) g ?_ (map_zero _)
      (fun u v a b => by rw [map_add,a,b,add_zero])
    intro e z h
    by_cases eq : d = e
    · subst e
      exact LinearMap.congr_fun m ⟨z,h⟩
    exact P.orth eq x.property h
  obtain ⟨x,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := C.grade d)).symm).mp inj f
  exact ⟨x,x.property,LinearMap.congr_fun h⟩

def Shift (C : Stress U vac T) (f : End ℂ A) (r : ℤ) : Prop :=
  ∀ d x, x ∈ C.grade d → f x ∈ C.grade (d-r)

variable {f : End ℂ A} {r : ℤ}
theorem exists_transpose (h : Shift C f r) (x : A) : ∃ y, ∀ z, P.B y z = P.B x (f z) := by
  have g : x ∈ ⨆ i, C.grade i := by rw [C.internal.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction C.grade (motive := fun x => ∃ y, ∀ z, P.B y z = P.B x (f z))
    g ?_ ⟨0,by simp⟩ ?_
  · intro d x m
    obtain ⟨y,my,t⟩ := P.represent (d+r) ((P.B x).comp (f.comp (C.grade (d+r)).subtype))
    refine ⟨y,fun z => ?_⟩
    have l : z ∈ ⨆ i, C.grade i := by rw [C.internal.submodule_iSup_eq_top];trivial
    refine Submodule.iSup_induction C.grade (motive := fun z => P.B y z = P.B x (f z)) l ?_
      (by simp) (fun _ _ a b => by rw [map_add,map_add,map_add,a,b])
    intro e z n
    by_cases eq : d+r = e
    · subst e
      exact t ⟨z,n⟩
    rw [P.orth eq my n,P.orth (by omega) m (h e z n)]
  · rintro a b ⟨x,s⟩ ⟨y,t⟩
    exact ⟨x+y,fun z => by rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,s,t]⟩

def transpose (h : Shift C f r) : End ℂ A where
  toFun := fun x => (P.exists_transpose h x).choose
  map_add' := fun x y => P.ext (fun z => by
    rw [(P.exists_transpose h _).choose_spec,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      (P.exists_transpose h _).choose_spec,(P.exists_transpose h _).choose_spec])
  map_smul' := fun a x => P.ext (fun z => by
    rw [(P.exists_transpose h _).choose_spec,RingHom.id_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,(P.exists_transpose h _).choose_spec])

theorem adj (h : Shift C f r) (x y) : P.B (P.transpose h x) y = P.B x (f y) :=
  (P.exists_transpose h x).choose_spec y

#print axioms adj
end Pairing
end MonsterRoute.Seeds
