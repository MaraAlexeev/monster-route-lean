import PrimeOrdinaryInput

/-! The same pre-type residue works on admissible actions of arbitrary
order. One actual generator sample detects type zero via its bottom
and the action of a single primitive horizontal phase. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n t : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

theorem TypeResidue.form (R : TypeResidue (U:=U) L t) (x : Label n) :
    ∃ k : ℤ, (L x).h = (x.1.val*x.2.val:ℕ)/(n:ℂ) +
      (x.1.val:ℂ)^2*t/(n:ℂ)^2 + k := by
  obtain ⟨b,h⟩ := R x.1.val x.2.val x.1.val_lt x.2.val_lt
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Prod.mk.eta] at h
  refine ⟨b,?_⟩
  push_cast at h ⊢
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linear_combination h

theorem TypeResidue.split (R : TypeResidue (U:=U) L 0) (x : Label n) :
    ∃ k : ℤ, (L x).h = ((x.1*x.2).val:ℂ)/n + k := by
  obtain ⟨b,h⟩ := R.form x
  let u := x.1.val*x.2.val
  have a : (x.1*x.2).val + n*(u/n) = u := by
    rw [ZMod.val_mul]
    exact Nat.mod_add_div u n
  have e : ((x.1*x.2).val:ℂ) + n*((u/n:ℕ):ℂ) = u := by exact_mod_cast a
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨b+(u/n:ℕ),?_⟩
  rw [h]
  change (u:ℂ)/n + _ + _ = _
  simp only [Int.cast_add,Int.cast_natCast,Nat.cast_zero,mul_zero,zero_div,add_zero]
  field_simp
  linear_combination -e

theorem SourceCover.detect (A : SourceCover I L) (hx : Good X) (adm : AdmissibleTurn X g n)
    (live : Nonempty (Sample (g^1) n)) (fusion : GeneratorSupport U L)
    (lt : t < n) (R : TypeResidue (U:=U) L t) : t = 0 := by
  obtain ⟨s⟩ := live
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  obtain ⟨P⟩ := ground_lift s hx per
  obtain ⟨x,⟨B⟩,bottom⟩ := P.bottom I per A.full
  obtain ⟨y,_,⟨J,nz⟩,k,h⟩ := P.link hx per A B 1
  have eq := fusion _ _ J nz
  subst y
  have one : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt adm.1
  obtain ⟨a,ha⟩ := R.old (0,1) rfl
  obtain ⟨b,hb⟩ := R.form x
  obtain ⟨c,hc⟩ := R.form ((0,1)+x)
  rw [ha,hb,hc,one] at h
  simp only [Prod.fst_add,Prod.snd_add,zero_add,Nat.cast_one,mul_one] at h
  have d := residue_eq (n:=n) (u:=x.1.val*(1+x.2).val)
    (v:=x.1.val*x.2.val+1) (k:=a+b+k-c) (by
      rw [Nat.cast_add,add_div]
      push_cast at h ⊢
      linear_combination h)
  simp at d
  have first : x.1 = 1 := by linear_combination d
  have den : ∀ s : Sample (g^1) n, ∃ m : ℕ, s.w = (m:ℂ)/n := by
    rw [pow_one]
    exact adm.2.2.2
  obtain ⟨m,hm⟩ := den s
  rw [bottom,hb,first,one] at hm
  push_cast at hm
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp at hm
  have z : (t:ℤ) = n*((m:ℤ)-x.2.val-b*n) := by
    exact_mod_cast (show (t:ℂ) = n*((m:ℂ)-x.2.val-b*n) by linear_combination hm)
  exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp ⟨_,z⟩) lt

#print axioms TypeResidue.split
#print axioms SourceCover.detect
end MonsterRoute.Canonical.Subdivision
