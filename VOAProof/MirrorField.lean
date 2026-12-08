import SeedDual

/-! Complete the other adjacent arrows by negative transposition at
the inverse coordinate. Old locality transfers as a polynomial
identity with both exponents reversed. -/
noncomputable section
namespace MonsterRoute.Seeds.Pairing
open VOA VOA.Reconstruction Module
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {T : End ℂ A}
    {vac : A} {U : Set (FormalDist (End ℂ A))} {C : Stress U vac T} (P : Pairing C)

theorem reverse (f g : FormalDist₂ (End ℂ A)) (a b : ℤ)
    (h : ∀ p q x y, P.B (f p q x) y = P.B x (g (a-p) (b-q) y))
    (n : ℕ) (p q : ℤ) (x y) :
    P.B (mulBySubPow n f p q x) y =
      (-1:ℂ)^n * P.B x (mulBySubPow n g (a+n-p) (b+n-q) y) := by
  induction n generalizing p q with
  | zero => simpa using h p q x y
  | succ n ih =>
    rw [mulBySubPow_succ,LinearMap.comp_apply,LinearMap.comp_apply,mulBySub_apply,mulBySub_apply,
      LinearMap.sub_apply,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,map_sub,ih,ih,Nat.cast_succ,
      show a+(n+1)-p-1 = a+n-p by ring,show b+(n+1)-q = b+n-(q-1) by ring,
      show a+(n+1)-p = a+n-(p-1) by ring,show b+n-(q-1)-1 = b+n-q by ring,pow_succ]
    ring

def Mirrors (a b : FormalDist (End ℂ A)) (l : ℤ) : Prop :=
  ∀ p x y, P.B (a p x) y = P.B x (b (l-p) y)

theorem transfer {a b f g : FormalDist (End ℂ A)} {l r : ℤ}
    (old : P.Mirrors a b l) (cur : ∀ q x y, P.B (f q x) y = -P.B x (g (r-q) y))
    (h : Local b g) : Local a f := by
  obtain ⟨n,k⟩ := h
  have z : ∀ p q x y, P.B (bracketDist a f p q x) y =
      P.B x (bracketDist b g (l-p) (r-q) y) := by
    intro p q x y
    rw [bracketDist_apply,bracketDist_apply,LinearMap.sub_apply,LinearMap.sub_apply,
      End.mul_apply,End.mul_apply,End.mul_apply,End.mul_apply,map_sub,LinearMap.sub_apply,map_sub,
      old,cur,cur,old]
    ring
  refine ⟨n,?_⟩
  apply FormalDist₂.ext
  intro p q
  apply LinearMap.ext
  intro x
  apply P.detects
  intro y
  rw [P.reverse _ _ _ _ z,k]
  change _ * P.B x 0 = 0
  rw [map_zero,mul_zero]

/-- Primarity for half of the arrows. Extend by zero elsewhere. -/
structure Part (C : Stress U vac T) where
  J : ℤ → End ℂ A
  primary : ∀ k p, ⁅C.L k,J p⁆ = -(p:ℂ) • J (k+p)

namespace Part
variable (K : Part C)

theorem shift (m : ℤ) : Shift C (K.J m) m := by
  intro d x h
  have e := DFunLike.congr_fun (K.primary 0 m) x
  rw [Stress.L,zero_add,zero_add,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,
    End.mul_apply,(C.weight _ _).mp h,map_smul,LinearMap.smul_apply] at e
  rw [C.weight,Int.cast_sub,sub_eq_iff_eq_add.mp e]
  module

def reflected (m : ℤ) := -P.transpose (K.shift (-m))
def full (m : ℤ) := K.J m + K.reflected P m

theorem reflected_at (m : ℤ) (x y) :
    P.B (K.reflected P m x) y = -P.B x (K.J (-m) y) := by
  rw [reflected,LinearMap.neg_apply,map_neg,LinearMap.neg_apply,P.adj]

theorem skew (m : ℤ) (x y) : P.B (K.full P m x) y = -P.B x (K.full P (-m) y) := by
  simp only [full,LinearMap.add_apply,map_add]
  rw [K.reflected_at,P.sym x (K.reflected P (-m) y),K.reflected_at,neg_neg,P.sym y (K.J m x)]
  ring

theorem reflected_primary (k m : ℤ) :
    ⁅C.L k,K.reflected P m⁆ = -(m:ℂ) • K.reflected P (k+m) := by
  apply LinearMap.ext
  intro x
  apply P.ext
  intro y
  have t := DFunLike.congr_fun (K.primary (-k) (-m)) y
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    LinearMap.smul_apply,Int.cast_neg,neg_neg,← neg_add] at t
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    map_sub,LinearMap.sub_apply,P.vir,K.reflected_at,K.reflected_at,P.vir,LinearMap.smul_apply,
    map_smul,LinearMap.smul_apply,K.reflected_at]
  have e := congrArg (P.B x) t
  rw [map_sub,map_smul,smul_eq_mul] at e
  rw [smul_eq_mul]
  linear_combination e

theorem primary_full (k m : ℤ) :
    ⁅C.L k,K.full P m⁆ = -(m:ℂ) • K.full P (k+m) := by
  rw [full,full,lie_add,K.primary,K.reflected_primary,smul_add]

def field : FormalDist (End ℂ A) := fun p => K.J (-p-1)

theorem cross {a b : FormalDist (End ℂ A)} {l : ℤ}
    (old : P.Mirrors a b l) (h : Local a K.field) (z : Local b K.field) :
    Local a (C.moving (K.full P 1)) := by
  let v : FormalDist (End ℂ A) := fun p => K.reflected P (-p-1)
  have e : C.moving (K.full P 1) = K.field + v := by
    funext p
    rw [Stress.moving,C.recover (K.primary_full P)]
    rfl
  rw [e]
  apply VOA.Local.symm
  refine Local.add_left h.symm (VOA.Local.symm (P.transfer old (r := -2) ?_ z))
  intro q x y
  rw [show v q = K.reflected P (-q-1) from rfl,K.reflected_at,field,show -(-2-q)-1 = -(-q-1) by ring]

#print axioms primary_full
#print axioms cross
end Part
end MonsterRoute.Seeds.Pairing
