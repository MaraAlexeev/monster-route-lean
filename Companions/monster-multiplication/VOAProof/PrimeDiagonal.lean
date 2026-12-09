import PrimeWitnessTables

/-! Trivial diagonal before any vertical extension. The two scalar
implications are the ordinary double-skew and highest self-mode tests.
The argument needs the double comparison only at integral differences. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
open Gluing
variable {n : ℕ} {U : Obj} {L : Label n → LWModule U.V}

structure SkewTests (U : Obj) (L : Label n → LWModule U.V)
    (P : Cocycle (Label n) Phase) : Prop where
  double : ∀ x y, (∃ k : ℤ, (L (x+y)).h-(L x).h-(L y).h = (0:ℂ)+k) →
    scalar (-P.O x y) * scalar (-P.O y x) = 1
  top : ∀ x (I : IntertwiningOperator (L x).isMod (L x).isMod (L (x+x)).isMod),
    I ≠ 0 → ∀ u (k : ℤ), I.1 k u u ≠ 0 →
    (∀ m : ℕ, m ≠ 0 → I.1 ((k:ℂ)+m) u u = 0) →
    ∀ (Y : Obj) (v : Y.A), Y.V.smul v k v ≠ 0 →
      (∀ l : ℤ, k < l → Y.V.smul v l v = 0) → scalar (-P.O x x) = 1

private theorem phase_zero {a : Phase} (h : scalar (-a) = 1) : a = 0 := by
  have e : -a = 0 := congrArg Additive.ofMul (Units.ext h)
  exact neg_eq_zero.mp e

namespace SkewTests
variable {P : Cocycle (Label n) Phase} (s : SkewTests U L P)

include s

theorem diagonal_test (x) (t : TopPair U (L x) (L (x+x))) : P.O x x = 0 := by
  obtain ⟨I,u,k,nz,last,Y,v,h,m⟩ := t
  apply phase_zero
  refine s.top x I (fun z => nz (by rw [z];rfl)) u k nz (fun a ha => ?_) Y v h m
  rw [← Int.cast_natCast,← Int.cast_add]
  exact last _ (by omega)

omit s in
private theorem bottom_int (o : Ordinary U L) (x : Label n) (h : x.1*x.2 = 0) :
    ∃ k : ℤ, (L x).h = k := by
  obtain ⟨k,e⟩ := o.residue x _ (L x).realized
  exact ⟨k,by simpa [h] using e⟩

theorem zero_pair (o : Ordinary U L) (x y : Label n) (hx : x.1*x.2 = 0) (hy : y.1*y.2 = 0)
    (h : (x+y).1*(x+y).2 = 0) : P.O x y + P.O y x = 0 := by
  obtain ⟨a,p⟩ := bottom_int o x hx
  obtain ⟨b,q⟩ := bottom_int o y hy
  obtain ⟨c,r⟩ := bottom_int o _ h
  apply phase_zero
  rw [neg_add,scalar_add]
  exact s.double x y ⟨c-a-b,by rw [p,q,r];push_cast;ring⟩

theorem split (o : Ordinary U L) (x y : Label n) (hx : x.1*x.2 = 0) (hy : y.1*y.2 = 0)
    (h : (x+y).1*(x+y).2 = 0) :
    P.O (x+y) (x+y) = P.O x x + P.O y y := by
  rw [P.left,P.right,P.right]
  have p := P.pent x y x y
  rw [add_comm y x] at p
  linear_combination (norm := abel) -p + s.zero_pair o x y hx hy h

theorem along (o : Ordinary U L) (i : ℕ) :
    P.O (i,0) (i,0) = i • P.O (1,0) (1,0) := by
  induction i with
  | zero => rw [Nat.cast_zero,zero_smul];exact P.unit 0
  | succ i ih =>
    rw [Nat.cast_succ,show (((i:ZMod n)+1,0) : Label n) = ((i:ZMod n),0)+(1,0) by simp,
      s.split o _ _ (by simp) (by simp) (by simp),ih,add_smul,one_smul]

omit s in
private theorem odd_zero {a : Phase} (two : a+a = 0) {i : ℕ} (odd : Odd i)
    (h : i • a = 0) : a = 0 := by
  obtain ⟨k,rfl⟩ := odd
  rwa [add_smul,one_smul,mul_comm 2,mul_smul,two_smul,two,smul_zero,zero_add] at h

variable [NeZero n]

/-- This first-axis value is also the missing input to the full
quadratic trace formula used by reflection. -/
theorem first_axis (b : BeforeExtension U L) (su : StronglyRational U.V)
    (w : SignWitness U L) : P.O (1,0) (1,0) = 0 := by
  have two := s.zero_pair b.ordinary (1,0) (1,0) (by simp) (by simp) (by simp)
  rcases w with odd | ⟨x,i,odd,h,iso,t⟩
  · apply odd_zero two odd
    rw [← s.along b.ordinary,ZMod.natCast_self]
    exact P.unit 0
  apply odd_zero two odd
  obtain ⟨X,hx,⟨A⟩⟩ := b.source
  let j := oldIndex x.2
  have seen : Seen U (L (0,x.2)) := ⟨X,A.j,hx,A.put j,A.injective j,A.act j⟩
  have eq : ((i:ZMod n),0)+(0,x.2) = x := by rw [← h];simp
  have p := s.split b.ordinary ((i:ZMod n),0) (0,x.2) (by simp) (by simp) (eq.symm ▸ iso)
  rw [eq,s.diagonal_test x t,s.along b.ordinary,s.diagonal_test _ (seen.top_pair b su),add_zero] at p
  exact p.symm

theorem diagonal (b : BeforeExtension U L) (su : StronglyRational U.V)
    (w : SignWitness U L) (x : Label n) (iso : x.1*x.2 = 0) : P.O x x = 0 := by
  obtain ⟨X,hx,⟨A⟩⟩ := b.source
  let j := oldIndex x.2
  have seen : Seen U (L (0,x.2)) := ⟨X,A.j,hx,A.put j,A.injective j,A.act j⟩
  have eq : ((x.1.val:ZMod n),0)+(0,x.2) = x := by simp
  have p := s.split b.ordinary ((x.1.val:ZMod n),0) (0,x.2) (by simp) (by simp) (eq.symm ▸ iso)
  rw [eq,s.along b.ordinary,s.first_axis b su w,smul_zero,s.diagonal_test _ (seen.top_pair b su),zero_add] at p
  exact p

end SkewTests
#print axioms SkewTests.diagonal
end MonsterRoute.Canonical.Subdivision
