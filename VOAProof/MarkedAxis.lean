import OrbitSpectrum
import AxisWeights
import SimpleLoops

/-! Calibrate induction with the labelled automorphism. Its negative
numerator convention gives the inverse root in the double braiding.
At a primitive character, integral weights in the inducing module are
exactly the integral weights occupied by the irreducible twist. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional
universe v u
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {N : ℕ} [NeZero N] {A : Phases C (ZMod N)} {a : A.Onto} {R : Realization W C}
    {B : Axis A a R H} {g : Aut H} {X : C} {k : ℕ}

def Marked (B : Axis A a R H) (g : Aut H) : Prop :=
  g^N = 1 ∧ ∀ i x, B.split.put i x ∈ part g (Fractional.root N ^ i.val)

variable (mark : B.Marked g) (F : Orbit A a R)

include mark in
omit [Abelian C] in
theorem align_at (t : F.char 1 = ((Fractional.root N)^k)⁻¹) : B.Aligned F (g^k) N := by
  intro j u h i ne
  rw [← Fractional.phase_eq,mem] at h
  have z := congrArg (B.split.get i) h
  rw [map_smul] at z
  have m : B.split.get i ((g^k) u) = (Fractional.root N ^ i.val)^k • B.split.get i u := by
    nth_rw 1 [← B.split.total u]
    rw [map_sum,map_sum,Finset.sum_eq_single i,power (mark.2 i _),map_smul,B.split.same]
    · intro r _ no
      rw [power (mark.2 r _),map_smul,B.split.off i r no.symm,smul_zero]
    · simp
  have y := smul_left_injective ℂ ne (m.symm.trans z)
  have e := character_smul F (1 : ZMod N) i.val
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,t,inv_pow,← pow_right_comm] at e
  rw [show Channels.phase (-(j:ℂ)/N) = (Fractional.root N ^ j)⁻¹ by
    rw [Channels.phase,Fractional.root,← Complex.exp_nat_mul,← Complex.exp_neg];congr 1;ring,← y,e]

variable {S : SimpleScalars C} (s : Scalars R) (same : s.value = S.value)

include same in
theorem char_at {p : ℂ} (t : S.Pair (A.obj 1) (F.obj 0) p) : F.char 1 = p := by
  obtain ⟨d,rfl,h⟩ := t
  obtain ⟨m,u,v,nz⟩ := coefficient F (NeZero.pos N)
    (fun i => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]) 1 0 1 (add_zero _)
  have e : Channels.phase ((m:ℂ)/N) = F.char 1 :=
    Classical.byContradiction fun n => nz (F.op_zero _ _ _ _ _ n u v)
  rw [← e,← same]
  exact Classical.byContradiction fun n => nz (s.support _ _ _ _ h _ n u v)

structure Read (B : Axis A a R H) (P : LWModule W) (t : Sample (g^k) N) where
  put : P.carrier →ₗ[ℂ] t.carrier
  inj : Function.Injective put
  act : ∀ u l x, put (P.isMod.act u l x) =
    t.twist.YM (B.split.put 0 (B.base u)) (l*N) (put x)
  live : ∀ w, P.isMod.weight w ≠ ⊥ → t.twist.weight w ≠ ⊥
  back : IsPrimitiveRoot (Fractional.root N ^ k) N → Channels.phase P.h = 1 →
    ∀ w : ℤ, t.twist.weight w ≠ ⊥ → P.isMod.weight w ≠ ⊥

include mark same in
theorem read_at (c : C2Cofinite W) (x : HasInverse X)
    (pair : S.Pair (A.obj 1) X ((Fractional.root N ^ k)⁻¹)) :
    ∃ t : Sample (g^k) N, Nonempty (B.Read (R.model X x) t) := by
  obtain ⟨Q,rfl⟩ := A.pointed a R s X x
  have eq := char_at Q s same pair
  obtain ⟨t,⟨u⟩⟩ := spectrum Q (fun i => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    c (align_at mark Q eq) (by rw [← pow_mul,mul_comm,pow_mul,mark.1,one_pow])
  refine ⟨t,⟨⟨u.put 0,u.inj 0,u.act 0,fun w z => (u.weights w).mpr ⟨0,z⟩,?_⟩⟩⟩
  intro pr int w nz
  obtain ⟨i,m⟩ := (u.weights _).mp nz
  have z := integral_only B Q (eq.symm ▸ pr.inv) int i w m
  subst i
  exact m

#print axioms read_at
end MonsterRoute.OppositeTensor.Phases.Axis
