import PointedOrbit
import OrbitModule
import FractionalDegree

/-! Every invertible ordinary module occurs in a twist by some power
of the given generator. The character determines the power. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional
universe v u
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    (B : Axis A a R H) {g : Aut H} {N : ℕ}

structure Label (B : Axis A a R H) (g : Aut H) (N : ℕ) where
  pos : 0 < N
  q : G
  period : N • q = 0
  index : G → ℕ
  generate : ∀ i, index i • q = i
  eig : ∀ i x, B.split.put i x ∈ part g (Fractional.root N ^ index i)

variable {B} (L : B.Label g N) (F : Orbit A a R)

omit [Fintype G] in
theorem character_smul (i : G) (n : ℕ) : F.char (n • i) = F.char i ^ n := by
  induction n with
  | zero => rw [zero_smul,F.first,pow_zero]
  | succ n ih => rw [succ_nsmul,F.add,ih,pow_succ]

include L in
theorem aligns : ∃ k < N, B.Aligned F (g^k) N := by
  have t : (F.char L.q)⁻¹ ^ N = 1 := by
    rw [inv_pow,← character_smul,L.period,F.first,inv_one]
  let _ : NeZero N := ⟨L.pos.ne'⟩
  obtain ⟨k,hk,e⟩ := (Fractional.primitive L.pos).eq_pow_of_pow_eq_one t
  refine ⟨k,hk,fun j u h i ne => ?_⟩
  rw [← Fractional.phase_eq,mem] at h
  have z := congrArg (B.split.get i) h
  rw [map_smul] at z
  have m : B.split.get i ((g^k) u) = (Fractional.root N ^ L.index i)^k • B.split.get i u := by
    nth_rw 1 [← B.split.total u]
    rw [map_sum,map_sum,Finset.sum_eq_single i,power (L.eig i _),map_smul,B.split.same]
    · intro r _ no
      rw [power (L.eig r _),map_smul,B.split.off i r no.symm,smul_zero]
    · simp
  have y := smul_left_injective ℂ ne (m.symm.trans z)
  rw [pow_right_comm,e,inv_pow,← character_smul,L.generate] at y
  rw [show Channels.phase (-(j:ℂ)/N) = (Fractional.root N ^ j)⁻¹ by
    rw [Channels.phase,Fractional.root,← Complex.exp_nat_mul,← Complex.exp_neg];congr 1;ring,← y,inv_inv]

include L in
theorem induce (c : C2Cofinite W) (S : Scalars R) (X : C) (x : HasInverse X) :
    ∃ k < N, ∃ (M : Type) (_a : AddCommGroup M) (_m : @Module ℂ M _ _a.toAddCommMonoid)
      (T : TwistedModule (g^k) N M) (p : (R.model X x).carrier →ₗ[ℂ] M),
      Function.Injective p ∧
      ∀ u i y, p ((R.model X x).isMod.act u i y) =
        T.YM (B.split.put 0 (B.base u)) (i*N) (p y) := by
  obtain ⟨Q,rfl⟩ := A.pointed a R S X x
  obtain ⟨k,h,t⟩ := aligns L Q
  refine ⟨k,h,RowSum.Space Q.row,_,_,B.twisted Q c L.pos t,RowSum.put Q.row 0,?_,?_⟩
  · intro y z eq
    exact (RowSum.same Q.row 0 y).symm.trans ((congrFun eq 0).trans (RowSum.same Q.row 0 z))
  · exact fun u i y => (B.integral_on Q N L.pos u i 0 y).symm

#print axioms aligns
#print axioms induce
end MonsterRoute.OppositeTensor.Phases.Axis
