import RowPrimitive

/-! The two translations enumerate the actual labels even before
the carry vanishes. Their twists are computed on the same labels. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Matrix Finset
set_option maxHeartbeats 1800000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J]
    {n : ℕ} [NeZero n] {D : RowData J}

namespace Translation
variable (P Q : Translation D)

theorem determined (e : P.p 0 = Q.p 0) (x : J) : P.p x = Q.p x := by
  by_contra ne
  have h := P.rule x (P.p x)
  rw [e,Q.rule,ite_eq_right ne,ite_eq_left rfl] at h
  exact zero_ne_one h

theorem fixes (e : P.p 0 = 0) (x : J) : P.p x = x :=
  P.determined (identity D) e x

theorem exchange (x : J) : P.p (Q.p x) = Q.p (P.p x) :=
  (P.compose Q).determined (Q.compose P) (P.commute_at Q) x

theorem add (i k : ℕ) (x : J) :
    (P.power (i+k)).p x = (P.power i).p ((P.power k).p x) := by
  induction i with
  | zero => rw [zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,power_apply,ih,power_apply]

omit [NeZero n] in
theorem reduce (period : (P.power n).p 0 = 0) (k : ℕ) (x : J) :
    (P.power (k%n)).p x = (P.power k).p x := by
  have h (j : ℕ) : (P.power (n*j)).p x = x := by
    induction j with
    | zero => rw [mul_zero]; rfl
    | succ j ih => rw [mul_add,mul_one,P.add,(P.power n).fixes period,ih]
  conv_rhs => rw [← Nat.mod_add_div k n,P.add,h]

end Translation

namespace Axis
open scoped Classical
variable (B : Axis D n) (Q : Translation D)

def label (x : ZMod n × ZMod n) : J := (Q.power x.1.val).p (B.H x.2)

theorem grade_pow (x : J) : B.P.ratio x ^ n = 1 := by
  have p : (B.P.power n).p 0 = 0 := by rw [B.along,ZMod.natCast_self,B.zero]
  have e := B.phase n x
  rw [(B.P.power n).fixes p] at e
  exact mul_right_cancel₀ (D.nz x) (e.symm.trans (one_mul _).symm)

theorem grade_label (i j : ZMod n) :
    B.P.ratio (B.label Q (i,j)) = B.P.ratio (Q.p 0) ^ i.val := by
  change B.P.ratio ((Q.power i.val).p (B.H j)) = _
  rw [Translation.rates,(B.neutral _).mpr ⟨j,rfl⟩,mul_one]

theorem bijective (root : IsPrimitiveRoot (B.P.ratio (Q.p 0)) n) :
    Function.Bijective (B.label Q) := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have h := congrArg B.P.ratio eq
    rw [B.grade_label,B.grade_label] at h
    have e : i = k := ZMod.val_injective n (root.pow_inj i.val_lt k.val_lt h)
    subst k
    have u : j = l := B.H.injective ((Q.power i.val).p.injective eq)
    rw [u]
  intro x
  obtain ⟨i,lt,h⟩ := root.eq_pow_of_pow_eq_one (B.grade_pow x)
  obtain ⟨v,rfl⟩ := (Q.power i).p.surjective x
  rw [Translation.rates] at h
  have a : B.P.ratio v = 1 :=
    mul_left_cancel₀ (pow_ne_zero i (B.P.nonzero _)) (h.symm.trans (mul_one _).symm)
  obtain ⟨j,rfl⟩ := (B.neutral v).mp a
  refine ⟨(i,j),?_⟩
  simp [label,ZMod.val_natCast,Nat.mod_eq_of_lt lt]

theorem twist (i j : ZMod n) :
    D.T (B.label Q (i,j)) / D.T 0 =
      (D.T (Q.p 0) / D.T 0) ^ (i.val^2) * B.P.ratio (Q.p 0) ^ (i.val*j.val) := by
  have h : (B.P.power j.val).p 0 = B.H j := by rw [B.along,ZMod.natCast_zmod_val]
  change D.T ((Q.power i.val).p (B.H j)) / D.T 0 = _
  rw [← h,Translation.exchange,B.phase,Translation.rates,Translation.unit,mul_one,
    mul_div_assoc,Translation.quadratic,pow_mul,mul_comm]

include B in
theorem torsion : (D.T (Q.p 0) / D.T 0) ^ (n^2) = 1 := by
  have h : B.P.ratio ((Q.power n).p 0) = 1 := by
    rw [Translation.rates,B.grade_pow,Translation.unit,one_mul]
  obtain ⟨j,e⟩ := (B.neutral _).mp h
  rw [← Q.quadratic,← e,B.flat,div_self (D.nz 0)]

theorem no_carry (root : IsPrimitiveRoot (B.P.ratio (Q.p 0)) n)
    (one : D.T (Q.p 0) / D.T 0 = 1) : (Q.power n).p 0 = 0 := by
  have h : B.P.ratio ((Q.power n).p 0) = 1 := by
    rw [Translation.rates,B.grade_pow,Translation.unit,one_mul]
  obtain ⟨j,e⟩ := (B.neutral _).mp h
  have a : (B.P.power j.val).p 0 = (Q.power n).p 0 := by
    rw [B.along,ZMod.natCast_zmod_val,e]
  have f := congrArg Q.ratio a
  rw [Translation.rates,Translation.rates,Translation.unit,mul_one,mul_one,
    Q.central_square,one,one_pow,one_pow,Translation.symmetric] at f
  have l : j.val = 0 := root.pow_inj j.val_lt (NeZero.pos n) (f.trans (pow_zero _).symm)
  rw [← a,l]
  rfl

theorem split (root : IsPrimitiveRoot (B.P.ratio (Q.p 0)) n)
    (one : D.T (Q.p 0) / D.T 0 = 1)
    (x y : ZMod n × ZMod n) (z : J) :
    D.N (B.label Q x) (B.label Q y) z = if z = B.label Q (x+y) then 1 else 0 := by
  let P := (Q.power x.1.val).compose (B.P.power x.2.val)
  have base : P.p 0 = B.label Q x := by
    change (Q.power x.1.val).p ((B.P.power x.2.val).p 0) = _
    rw [B.along,ZMod.natCast_zmod_val]
    rfl
  have e : P.p (B.label Q y) = B.label Q (x+y) := by
    change (Q.power x.1.val).p ((B.P.power x.2.val).p ((Q.power y.1.val).p (B.H y.2))) =
      (Q.power (x.1+y.1).val).p (B.H (x.2+y.2))
    rw [(B.P.power _).exchange (Q.power _),← Q.add,ZMod.val_add,
      Q.reduce (B.no_carry Q root one)]
    have h : B.H y.2 = (B.P.power y.2.val).p 0 := by rw [B.along,ZMod.natCast_zmod_val]
    rw [h,← B.P.add,B.along,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← base,P.rule,e]

#print axioms bijective
#print axioms twist
#print axioms torsion
#print axioms split
end Axis
end MonsterRoute.Fusion.RowData
