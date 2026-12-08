import HalfFields
import GluedVOA
import PhaseSpan

/-! The exact dual grading on a cyclic line after scalar normalization.
Its neutral copy is the original zero block, even before any sectors
of a twisted module have been identified. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {N : ℕ} [NeZero N] {a : ℂ}

structure Line (V : VertexOperatorAlgebra A) (N : ℕ) [NeZero N] extends Blocks (ZMod N) A where
  unit : toBlocks.In 0 V.vacuum
  stress : toBlocks.In 0 V.conformalVector
  product : ∀ {i j x y}, toBlocks.In i x → toBlocks.In j y → ∀ m, toBlocks.In (i+j) (V.smul x m y)

namespace Line
variable (P : Line V N)

def scale (a : ℂ) : End ℂ A := ∑ i, a^i.val • P.p i

theorem on_block (a : ℂ) {i x} (hx : P.toBlocks.In i x) : P.scale a x = a^i.val • x := by
  rw [scale,LinearMap.sum_apply,Finset.sum_eq_single i,LinearMap.smul_apply,hx]
  · intro j _ ne
    have e := P.other j i ne x
    rw [hx] at e
    rw [LinearMap.smul_apply,e,smul_zero]
  · simp

theorem cancel (a b : ℂ) (eq : a*b = 1) (x : A) : P.scale a (P.scale b x) = x := by
  refine P.toBlocks.total_of_add x (fun y => P.scale a (P.scale b y) = y)
    (fun _ _ h t => by rw [map_add,map_add,h,t]) (fun i => ?_)
  rw [P.on_block b (P.same i x),map_smul,P.on_block a (P.same i x),smul_smul,← mul_pow,mul_comm b a,eq,one_pow,one_smul]

theorem add_label (pr : IsPrimitiveRoot a N) (i j : ZMod N) :
    a^(i+j).val = a^i.val * a^j.val := by
  rw [ZMod.val_add,← pow_eq_pow_mod _ pr.pow_eq_one,pow_add]

def turn (pr : IsPrimitiveRoot a N) : Aut V where
  toLinearEquiv :=
    { P.scale a with
      invFun := P.scale a⁻¹
      left_inv := P.cancel _ _ (inv_mul_cancel₀ (pr.ne_zero (NeZero.ne N)))
      right_inv := P.cancel _ _ (mul_inv_cancel₀ (pr.ne_zero (NeZero.ne N))) }
  map_vacuum := by
    change P.scale a _ = _
    rw [P.on_block a P.unit,ZMod.val_zero,pow_zero,one_smul]
  map_omega := by
    change P.scale a _ = _
    rw [P.on_block a P.stress,ZMod.val_zero,pow_zero,one_smul]
  map_smul' := by
    intro x m y
    let E (u v) := P.scale a (V.smul u m v) = V.smul (P.scale a u) m (P.scale a v)
    change E x y
    refine P.toBlocks.total_of_add x (fun u => E u y) (fun _ _ h t => by
      unfold E at *
      rw [V.smul_add_left,map_add,map_add,V.smul_add_left,h,t]) (fun i => ?_)
    refine P.toBlocks.total_of_add y (E (P.p i x)) (fun _ _ h t => by
      unfold E at *
      rw [V.smul_add_right,map_add,map_add,V.smul_add_right,h,t]) (fun j => ?_)
    unfold E
    rw [P.on_block a (P.product (P.same i x) (P.same j y) m),P.on_block a (P.same i x),P.on_block a (P.same j y),
      V.smul_smul_left,V.smul_smul_right,smul_smul,add_label pr]

theorem eigen (pr : IsPrimitiveRoot a N) {i x} (hx : P.toBlocks.In i x) :
    x ∈ part (P.turn pr) (a^i.val) := mem.mpr (P.on_block a hx)

theorem projection (pr : IsPrimitiveRoot a N) (i x) :
    P.p i (P.turn pr x) = a^i.val • P.p i x := by
  change P.p i (P.scale a x) = _
  rw [scale,LinearMap.sum_apply,map_sum,Finset.sum_eq_single i,LinearMap.smul_apply,map_smul,P.same]
  · intro j _ ne
    rw [LinearMap.smul_apply,map_smul,P.other i j (Ne.symm ne),smul_zero]
  · simp

theorem fixed (pr : IsPrimitiveRoot a N) (x) : P.turn pr x = x ↔ P.p 0 x = x := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · conv_rhs => rw [← P.total x]
    symm
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · intro i _ ne
      have nz : i.val ≠ 0 := fun e => ne (by rw [← ZMod.natCast_zmod_val i,e,Nat.cast_zero])
      have dif := pr.pow_ne_one_of_pos_of_lt nz i.val_lt
      have t := P.projection pr i x
      rw [h] at t
      have e : (a^i.val - 1) • P.p i x = 0 := by rw [sub_smul,one_smul,← t,sub_self]
      exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr dif)
    · simp
  · have t := mem.mp (P.eigen pr (show P.toBlocks.In 0 x from h))
    rwa [ZMod.val_zero,pow_zero,one_smul] at t

theorem period (pr : IsPrimitiveRoot a N) : P.turn pr ^ N = 1 := by
  apply Aut.ext
  apply LinearEquiv.ext
  intro x
  refine P.toBlocks.total_of_add x (fun y => (P.turn pr ^ N) y = y)
    (fun _ _ h t => by rw [map_add,h,t]) (fun i => ?_)
  rw [power (P.eigen pr (P.same i x)),← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow,one_smul]

theorem exact_order (pr : IsPrimitiveRoot a N) (hn : 1 < N)
    (live : ∃ x, P.p 1 x = x ∧ x ≠ 0) : orderOf (P.turn pr) = N := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (P.period pr)) ?_
  obtain ⟨x,hx,nx⟩ := live
  have e := power (P.eigen pr (show P.toBlocks.In 1 x from hx)) (orderOf (P.turn pr))
  have one : (1 : ZMod N).val = 1 := by
    simpa using ZMod.val_natCast_of_lt hn
  rw [pow_orderOf_eq_one,Aut.one_apply,one,pow_one] at e
  have z : (a ^ orderOf (P.turn pr)-1) • x = 0 := by rw [sub_smul,one_smul,← e,sub_self]
  exact (pr.pow_eq_one_iff_dvd _).mp (sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right nx))

theorem commutes (pr : IsPrimitiveRoot a N) (i x) :
    P.p i (P.turn pr x) = P.turn pr (P.p i x) :=
  (P.projection pr i x).trans (mem.mp (P.eigen pr (P.same i x))).symm

theorem commutes_pow (pr : IsPrimitiveRoot a N) (i x) (n : ℕ) :
    P.p i ((P.turn pr^n) x) = (P.turn pr^n) (P.p i x) := by
  induction n with
  | zero => rw [pow_zero,Aut.one_apply,Aut.one_apply]
  | succ n ih => rw [pow_succ',Aut.mul_apply,Aut.mul_apply,P.commutes,ih]

theorem aligned (pr : IsPrimitiveRoot a N) (i n j x)
    (hx : x ∈ (P.turn pr ^ n).twistedEigenspace 2 j) :
    P.p i x ∈ (P.turn pr ^ n).twistedEigenspace 2 j := by
  rw [← phase_eq,mem] at hx ⊢
  rw [← P.commutes_pow,hx,map_smul]

theorem parity (pr : IsPrimitiveRoot a N) {n : ℕ} (eq : N = 2*n)
    {i j x} (hx : P.toBlocks.In i x) (nz : x ≠ 0)
    (ph : x ∈ (P.turn pr ^ n).twistedEigenspace 2 j) : i.val % 2 = j % 2 := by
  have pp := NeZero.pos N
  have h : a^n = -1 := by
    have sq : (a^n)^2 = 1 := by rw [← pow_mul,mul_comm n 2,← eq,pr.pow_eq_one]
    exact (sq_eq_one_iff.mp sq).resolve_left (pr.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  have r : root 2 = -1 := (sq_eq_one_iff.mp (primitive (by decide : 0 < 2)).pow_eq_one).resolve_left
    (by simpa using (primitive (by decide : 0 < 2)).pow_ne_one_of_pos_of_lt (by decide : 1 ≠ 0) (by decide))
  rw [← phase_eq,mem,power (P.eigen pr hx),← pow_mul,mul_comm i.val n,pow_mul,h,r] at ph
  have e := smul_left_injective ℂ nz ph
  rw [pow_eq_pow_mod i.val (by norm_num : (-1:ℂ)^2 = 1),pow_eq_pow_mod j (by norm_num : (-1:ℂ)^2 = 1)] at e
  rcases Nat.mod_two_eq_zero_or_one i.val with u|u <;>
    rcases Nat.mod_two_eq_zero_or_one j with v|v
  · exact u.trans v.symm
  · norm_num [u,v] at e
  · norm_num [u,v] at e
  · exact u.trans v.symm

end Line

def normalizedLine {D : Gluing.Fields (ZMod N) A} (C : Gluing.Conformal D) (S : D.P.Solution) :
    Line (C.build S) N where
  p := D.proj
  total := D.total
  same := D.idem
  other := D.off
  unit := C.vac_zero
  stress := C.stress_zero
  product := by
    intro i j x y hx hy m
    change D.proj (i+j) ((C.build S).smul x m y) = _
    obtain ⟨b,_,e⟩ := (C.extends_build S).2.2.2.2.2 i j
    rw [e x y hx hy m,map_smul,mode,D.shifts i j x y hx hy (-m-1)]

#print axioms Line.exact_order
#print axioms normalizedLine
end MonsterRoute.Fractional.Column
