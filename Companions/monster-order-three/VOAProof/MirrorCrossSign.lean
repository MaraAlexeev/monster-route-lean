import MirrorAxisSigns

/-! The mutual_sign exchange of the two primitive axes is determined by
the residue of the destination weight. This uses opposite skew maps
as inverses and fixes the sign of the complex phase. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.SkewIntertwiner VOA.Huang VOA.Huang.BraidingSkew Channels
open Canonical.Subdivision Gluing
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q N : LWModule U}

theorem double_phase (I : Op P Q N) (J : Op Q P N) (i : Spans I) (j : Spans J)
    {a b : ℂ} (first : SwapTest a I J) (back : SwapTest b J I)
    (m u v) (nz : I.1 m u v ≠ 0) : a*b = omegaPhase m * omegaPhase m := by
  let L := Lm1 N.isMod.toWeakModule
  have t := trunc_of_isIntertwining I.property
  have z := skewModes_skewModes (c' := fun m => (omegaPhase m)⁻¹) (L := L) omegaPhase_succ
    (fun m => inv_mul_cancel₀ (omegaPhase_ne_zero m)) t
  have e : skewModes L omegaPhase (skewModes L omegaPhase I.1) = a • b • I.1 := by
    rw [swap_of_test j first,skewModes_smul L _ (trunc_of_isIntertwining J.property),swap_of_test i back]
  have f := congrArg (fun Y => Y m u v) z
  have g := congrArg (fun Y => Y m u v) e
  have tr := trunc_skewModes (L := L) omegaPhase I.1
  have f' := (skewModes_apply (L := L) (c := fun m => (omegaPhase m)⁻¹) tr m u v).symm.trans f
  have g' := (skewModes_apply (L := L) (c := omegaPhase) tr m u v).symm.trans g
  apply smul_left_injective ℂ nz
  change (a*b) • I.1 m u v = (omegaPhase m * omegaPhase m) • I.1 m u v
  rw [mul_smul,mul_smul]
  change omegaPhase m • sSum L (skewModes L omegaPhase I.1) m v u = a • b • I.1 m u v at g'
  rw [← g']
  exact congrArg (omegaPhase m • ·) ((inv_smul_eq_iff₀ (omegaPhase_ne_zero m)).mp f')

def turn := (2:ℂ) * Real.pi * Complex.I

theorem integer_turn (k : ℤ) : Complex.exp ((k:ℂ)*turn) = 1 := by
  rw [turn,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem mutual_sign (I : Op P Q N) (J : Op Q P N) (i : Spans I) (j : Spans J)
    {a b : ℂ} (first : SwapTest a I J) (back : SwapTest b J I)
    {z : ℂ} (r : ∃ l : ℤ, N.h-P.h-Q.h = z+l) : a*b = Complex.exp (turn*z) := by
  have temp := back
  obtain ⟨m,u,v,nz,_⟩ := temp
  have h : m ∈ Set.range (fun k : ℤ => P.h+Q.h-N.h-k-1) :=
    Classical.byContradiction fun e => nz (weight_coset I.property m e u v)
  obtain ⟨k,rfl⟩ := h
  obtain ⟨l,eq⟩ := r
  rw [double_phase I J i j first back _ _ _ nz,omegaPhase,← Complex.exp_add]
  have t : -((Real.pi:ℂ)*Complex.I)*(P.h+Q.h-N.h-k-1+1) +
      -((Real.pi:ℂ)*Complex.I)*(P.h+Q.h-N.h-k-1+1) = turn*z + ((l+k:ℤ):ℂ)*turn := by
    rw [Int.cast_add]
    unfold turn
    linear_combination 2 * (Real.pi:ℂ) * Complex.I * eq
  rw [t,Complex.exp_add,integer_turn,mul_one]

variable {n : ℕ} [NeZero n] {B : Obj} {L : Label n → LWModule B.V}

theorem cross_sign (r : Residues (U := B) L) (dim : Dimensions (U := B) L)
    (I : Op (L (1,0)) (L (0,1)) (L (1,1)))
    (J : Op (L (0,1)) (L (1,0)) (L (1,1))) (i : I ≠ 0) (j : J ≠ 0)
    {a b : ℂ} (first : SwapTest a I J) (back : SwapTest b J I) :
    a*b = Complex.exp (turn/n) := by
  have d := lines_of_dimensions dim
  have l : Spans I := by
    have t := grid_spans d (1,0) (0,1)
    rw [show ((1,0):Label n)+(0,1)=(1,1) by ext <;> simp] at t
    exact t I i
  have m : Spans J := by
    have t := grid_spans d (0,1) (1,0)
    rw [show ((0,1):Label n)+(1,0)=(1,1) by ext <;> simp] at t
    exact t J j
  rw [show turn/n=turn*(1/n) by ring]
  refine mutual_sign I J l m first back ?_
  obtain ⟨x,h⟩ := r (1,0)
  obtain ⟨y,k⟩ := r (0,1)
  obtain ⟨z,q⟩ := r (1,1)
  simp only [mul_zero,ZMod.val_zero,Nat.cast_zero,zero_div,zero_add,mul_one] at h k q
  have v : (n:ℤ) ∣ ((1:ZMod n).val:ℤ)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simp
  obtain ⟨t,e⟩ := v
  have a' : ((1:ZMod n).val:ℂ)-1 = (n:ℂ)*t := by exact_mod_cast e
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨z-x-y+t,?_⟩
  rw [q,h,k]
  push_cast
  field_simp
  linear_combination a'

#print axioms cross_sign
end MonsterRoute.Reflection.Single.Series
end
