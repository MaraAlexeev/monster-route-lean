import ColumnGrading

/-! The row labels implement the dual symmetry on every column.
Its column power is the conformal rotation. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

def scale (j : Fin n) : End ℂ (T.space j) where
  toFun x i := T.a^i.val • x i
  map_add' := by intro x y; funext i; simp [smul_add]
  map_smul' := by intro b x; funext i; simp [smul_comm b]

theorem scale_pow (d : ℕ) (x : T.space j) (i : Fin n) :
    ((T.scale j)^d) x i = (T.a^i.val)^d • x i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',End.mul_apply,pow_succ' (T.a^i.val)]
    change T.a^i.val • ((T.scale j)^d) x i = _
    rw [ih,smul_smul]

theorem scale_period (j : Fin n) : (T.scale j)^n = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [T.scale_pow,T.root_eq,one_smul]
  rfl

theorem phase_turn (i : Fin n) {h} (x : T.cell j i)
    (hx : x.val ∈ (T.rows i).X.twist.weight h) :
    (Fractional.root n ^ j.val)^i.val • x = PowerSectors.turn h • x := by
  have p (d : ℕ) : ((T.rows i).R^d) x.val = (Fractional.root n ^ j.val)^d • x.val := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul,End.mem_eigenspace_iff.mp x.property,
        smul_smul,pow_succ]
  exact Subtype.ext ((p i.val).symm.trans ((T.rows i).law.row.lift.spin h x.val hx))

namespace Column
variable {T} (C : T.Column j)

theorem spin (h : ℂ) (x : T.space j) (hx : x ∈ T.grade j h) :
    ((T.scale j)^C.c) x = PowerSectors.turn h • x := by
  funext i
  rw [T.scale_pow,pow_right_comm,C.align]
  exact T.phase_turn i (x i) (hx i)

theorem implement (u : B) (q : ℤ) (x : T.space j) :
    T.scale j (C.field u q x) = C.field (T.z u) q (T.scale j x) := by
  funext i
  change T.a^i.val • C.field u q x i = _
  rw [C.field_apply,C.field_apply,Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  let b := T.a^i.val/T.a^k.val
  have nz : b ≠ 0 := div_ne_zero (T.nz i) (T.nz k)
  have rt : b^n = 1 := by unfold b; rw [div_pow,T.root_eq,T.root_eq,div_one]
  have eq : avg T.z n b (T.z u) = b • avg T.z n b u := by
    have h := average_power (z := T.z) b n 1 u
    rw [pow_one] at h
    exact h.symm.trans (mem.mp (avg_mem T.period nz rt u))
  have act : C.arrow i k q (T.z u) = b • C.arrow i k q u := by
    unfold arrow Reader.charged
    rw [LinearMap.comp_apply,LinearMap.comp_apply,eq,map_smul]
  rw [act,LinearMap.smul_apply]
  change _ = b • C.arrow i k q u (T.a^k.val • x k)
  rw [map_smul,smul_smul,show b*T.a^k.val = T.a^i.val from div_mul_cancel₀ _ (T.nz k)]

#print axioms spin
#print axioms implement
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
