import PrimitiveMatch
import FiniteZhu

/-! Neutral Zhu certificates using only the old action on the rows.
The test is defined before any unknown moving products. A restricted
dual functional takes the place of the opposite input. -/
noncomputable section
namespace MonsterRoute.Canonical.Static
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A]

structure Data (A B : Type) [AddCommGroup A] [Module ℂ A] where
  grade : ℤ → Submodule ℂ A
  turn : End ℂ A
  down : End ℂ A
  up : End ℂ A
  old : B → FormalDist (End ℂ A)
  vac : Dual ℂ A

namespace Data
variable (D : Data A B)

/-- Act on the right by an old insertion via skew symmetry. -/
def right (u : A) (m : ℤ) (w : B) : A :=
  ∑ᶠ j : ℕ, ((j.factorial : ℂ)⁻¹) • sgn (-m-1-j) •
    ((D.up ^ j) (D.old w (-m-1-j) u))

/-- Test the old output against every old state. -/
def read (d : ℤ) (u : A) (m : ℤ) (f : Dual ℂ A) (w : B) : ℂ :=
  (-1:ℂ)^d • ∑ j ∈ Finset.range (d.toNat+1), ((j.factorial:ℂ)⁻¹) •
    f (D.right ((D.down ^ j) u) (2*d-m-2-j) w)

/-- A dual functional supported in a single weight and a single row. -/
def Supported (a : ℂ) (f : Dual ℂ A) : Prop :=
  (∃ d, ∀ e, d ≠ e → ∀ x ∈ D.grade e, f x = 0) ∧ ∀ x, f (D.turn x) = a * f x

def circles : Submodule ℂ (B → ℂ) :=
  Submodule.span ℂ {y | ∃ (a : ℂ) (d : ℕ) (u : A) (f : Dual ℂ A),
    D.turn u = a • u ∧ u ∈ D.grade d ∧ D.Supported a f ∧
      y = ∑ k ∈ Finset.range (d+1), cbz (d:ℤ) (k:ℤ) • D.read d u ((k:ℤ)-2) f}

def Test : Prop :=
  ∀ d : ℤ, 0 < d → ∀ x ∈ D.grade d, D.turn x = x → D.read d x (-1) D.vac ∈ D.circles

variable {V : VertexOperatorAlgebra A}
structure Realized (g : Aut V) (j : B → A) : Prop where
  grade : D.grade = V.grading
  turn : ∀ x, D.turn x = g x
  down : D.down = V.L 1
  up : D.up = V.L (-1)
  old : ∀ w, D.old w = V.Y (j w)
  covers : ∀ x, g x = x → ∃ w, j w = x
  unit : D.vac V.vacuum = 1
  off : ∀ d : ℤ, 0 ≠ d → ∀ x ∈ V.grading d, D.vac x = 0

namespace Realized
variable {D} {g : Aut V} {j : B → A} (H : D.Realized g j)
    {Q : InvariantForm V} (inv : Q.IsFullyInvariant) (rad : Q.leftRadical = ⊥)

include H in
theorem vacuum (unit : Q.form V.vacuum V.vacuum = 1) : D.vac = Q.form V.vacuum := by
  apply LinearMap.ext
  intro x
  refine DoubleCover.by_grade V (fun y => D.vac y = Q.form V.vacuum y) ?_
    (fun _ _ a b => by rw [map_add,map_add,a,b]) x
  intro d y m
  by_cases e : 0 = d
  · subst d
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
    rw [map_smul,map_smul,H.unit,unit]
  rw [H.off _ e _ m,Q.orthogonal_of_ne e V.vacuum_mem m]

include H inv in
theorem reads {u d} (m : u ∈ V.grading d) (k x w) :
    D.read d u k (Q.form x) w = Q.form (V.smul u k x) (j w) := by
  rw [inv _ _ m]
  unfold read right
  simp only [H.down,H.up,H.old,V.skew_mode,V.T_eq_Lneg1]

include H rad in
theorem represents {a f} (t : D.Supported a f) : ∃ v, Q.form v = f := by
  obtain ⟨⟨d,e⟩,_⟩ := t
  rw [H.grade] at e
  obtain ⟨v,m,k⟩ := Products.represent rad d (f.comp (V.grading d).subtype)
  refine ⟨v,LinearMap.ext (fun x => DoubleCover.by_grade V (fun y => Q.form v y = f y) ?_
    (fun _ _ a b => by rw [map_add,map_add,a,b]) x)⟩
  intro l y n
  by_cases eq : d = l
  · subst l
    exact k ⟨y,n⟩
  rw [Q.orthogonal_of_ne eq m n,e _ eq _ n]

def trace (Q : InvariantForm V) (j : B → A) : A →ₗ[ℂ] (B → ℂ) where
  toFun := fun x w => Q.form x (j w)
  map_add' := fun x y => funext (fun w => by simp)
  map_smul' := fun c x => funext (fun w => by simp)

include H inv rad in
theorem generator {a : ℂ} {d : ℕ} {u : A} {f : Dual ℂ A}
    (p : D.turn u = a • u) (m : u ∈ D.grade d) (t : D.Supported a f) :
    (∑ k ∈ Finset.range (d+1), cbz (d:ℤ) (k:ℤ) • D.read d u ((k:ℤ)-2) f) ∈
      (O V ⊓ part g 1).map (trace Q j) := by
  obtain ⟨v,rfl⟩ := H.represents rad t
  rw [H.turn] at p
  rw [H.grade] at m
  have b : a • g v = v := by
    apply sub_eq_zero.mp
    have z : a • g v - v ∈ Q.leftRadical := by
      rw [InvariantForm.mem_leftRadical]
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := g.toLinearEquiv.surjective x
      have e := t.2 y
      rw [H.turn] at e
      change Q.form (a • g v - v) (g y) = 0
      rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
        DoubleCover.invariant inv,← e,sub_self]
    rwa [rad,Submodule.mem_bot] at z
  refine ⟨_,⟨residue_base_mem_O V m v,?_⟩,?_⟩
  · apply fixed.mpr
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,Aut.map_smul',p,V.smul_smul_left,← V.smul_smul_right,b]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    exact congrArg _ (funext fun w => (H.reads inv m _ _ w).symm)

include H inv rad in
theorem sound {n : ℕ} (pos : 0 < n) (per : g^n = 1)
    (unit : Q.form V.vacuum V.vacuum = 1) (test : D.Test)
    (d : ℤ) (hd : 0 < d) (x : A) (m : x ∈ V.grading d) (p : g x = x) : x ∈ O V := by
  have sub : D.circles ≤ (O V ⊓ part g 1).map (trace Q j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,l,u,f,t,m,h,rfl⟩
    exact H.generator inv rad t m h
  have h := sub (test d hd x (by rwa [H.grade]) (by rwa [H.turn]))
  rw [H.vacuum unit] at h
  obtain ⟨y,⟨o,f⟩,e⟩ := h
  have z : y-x = 0 := by
    apply Products.detect_fixed inv rad pos per ((part g 1).sub_mem f (fixed.mpr p))
    intro w mw
    obtain ⟨v,rfl⟩ := H.covers w (fixed.mp mw)
    have q := congrFun e v
    rw [H.reads inv m,V.smul_vacuum_neg_one] at q
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact q
  exact sub_eq_zero.mp z ▸ o

#print axioms sound
end Realized
end Data
end MonsterRoute.Canonical.Static
