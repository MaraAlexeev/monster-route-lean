import MirrorReducedChecks
import MirrorLatticeChannel

/-! Scalar tests for fixed ordinary arrows. Each associativity phase
needs only one nonzero matrix value. Each exchange phase needs only
one nonzero coefficient. These tests are exact complex equalities. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.SkewIntertwiner VOA.Huang VOA.Huang.MatrixCoeff VOA.Huang.BraidingSkew Channels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T M N : LWModule U}

def Test (a : ℂ) (I : Op P T S) (J : Op Q R T) (H : Op N R S) (G : Op P Q N) : Prop :=
  ∃ u ∈ vectors P, ∃ v ∈ vectors Q, ∃ x ∈ vectors R, ∃ f ∈ dual S, ∃ σ,
    ∃ z : ℝ, 1 < z ∧ z < 2 ∧
    complete (fun k => iterCoeff H.1 G.1 f u v x k (σ-k)) ((z:ℂ)-1) ≠ 0 ∧
    a * complete (fun k => prodCoeff I.1 J.1 f u v x k (σ-k)) z =
      complete (fun k => iterCoeff H.1 G.1 f u v x k (σ-k)) ((z:ℂ)-1)

def SwapTest (d : ℂ) (G : Op P Q N) (C : Op Q P N) : Prop :=
  ∃ m v u, C.1 m v u ≠ 0 ∧
    skewModes (Lm1 N.isMod.toWeakModule) omegaPhase G.1 m v u = d • C.1 m v u

theorem swap_of_test {d : ℂ} {G : Op P Q N} {C : Op Q P N} (line : Spans C)
    (test : SwapTest d G C) :
    skewModes (Lm1 N.isMod.toWeakModule) omegaPhase G.1 = d • C.1 := by
  let D : Op Q P N := ⟨_,isIntertwiningOperator_skewModes G.property omegaPhase_succ omegaPhase_ne_zero⟩
  obtain ⟨a,h⟩ := line D
  have e : skewModes (Lm1 N.isMod.toWeakModule) omegaPhase G.1 = a • C.1 := congrArg Subtype.val h
  obtain ⟨m,v,u,n,b⟩ := test
  rw [e] at b
  have eq : a = d := smul_left_injective ℂ n b
  exact eq ▸ e

theorem tests_suffice (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW) (t : T.IsIrreducibleLW) (m : M.IsIrreducibleLW)
    (I : Op P T S) (J : Op Q R T) (K : Op Q M S) (L : Op P R M)
    (H : Op N R S) (G : Op P Q N) (C : Op Q P N)
    (fg : Forced P Q N) (fc : Forced Q P N)
    (sh : Spans H) (sg : Spans G) (sc : Spans C)
    (a b d : ℂ) (left : Test a I J H G) (right : Test b K L H C) (swap : SwapTest d G C) :
    Checks (P := P) (Q := Q) (R := R) (S := S) (T := T) (M := M) (N := N) a (d*b)
      I.1 J.1 K.1 L.1 H.1 G.1 :=
  checks_of_exterior su p q r s K.property L.property H.property G.property C.property
    a b d (swap_of_test sc swap)
    (one_test su p q r s t I.property J.property H.property G.property (one_channel H G fg sh sg) a left)
    (one_test su q p r s m K.property L.property H.property C.property (one_channel H C fc sh sc) b right)

#print axioms tests_suffice
end MonsterRoute.Reflection.Single.Series
end
