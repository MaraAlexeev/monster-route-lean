import MirrorExchangeValue
import MirrorOneChannel

/-! It suffices to compare the exterior product in both orderings,
and to identify the single skew-symmetry scalar of the acting pair.
The reversed product on the other overlap then follows. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.SkewIntertwiner VOA.Huang VOA.Huang.MatrixCoeff
open VOA.Huang.BraidingSkew Channels Crossing
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T M N : LWModule U}
    {I : IntertwiningModes P.carrier T.carrier S.carrier}
    {J : IntertwiningModes Q.carrier R.carrier T.carrier}
    {K : IntertwiningModes Q.carrier M.carrier S.carrier}
    {L : IntertwiningModes P.carrier R.carrier M.carrier}
    {H : IntertwiningModes N.carrier R.carrier S.carrier}
    {G : IntertwiningModes P.carrier Q.carrier N.carrier}
    {C : IntertwiningModes Q.carrier P.carrier N.carrier}

def Exterior (a : ℂ)
    (I : IntertwiningModes P.carrier T.carrier S.carrier)
    (J : IntertwiningModes Q.carrier R.carrier T.carrier)
    (H : IntertwiningModes N.carrier R.carrier S.carrier)
    (G : IntertwiningModes P.carrier Q.carrier N.carrier) : Prop :=
  ∀ u ∈ vectors P, ∀ v ∈ vectors Q, ∀ x ∈ vectors R, ∀ f ∈ dual S, ∀ σ,
    ∀ z : ℝ, 1 < z → z < 2 →
      a * complete (fun k => prodCoeff I J f u v x k (σ-k)) z =
        complete (fun k => iterCoeff H G f u v x k (σ-k)) ((z:ℂ)-1)

theorem checks_of_exterior (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW)
    (k : IsIntertwiningOperator Q.isMod M.isMod S.isMod K)
    (l : IsIntertwiningOperator P.isMod R.isMod M.isMod L)
    (h : IsIntertwiningOperator N.isMod R.isMod S.isMod H)
    (g : IsIntertwiningOperator P.isMod Q.isMod N.isMod G)
    (c : IsIntertwiningOperator Q.isMod P.isMod N.isMod C)
    (a b d : ℂ) (swap : skewModes (Lm1 N.isMod.toWeakModule) omegaPhase G = d • C)
    (one : Exterior (P := P) (Q := Q) (R := R) (S := S) (T := T) (N := N) a I J H G)
    (two : Exterior (P := Q) (Q := P) (R := R) (S := S) (T := M) (N := N) b K L H C) :
    Checks (P := P) (Q := Q) (R := R) (S := S) (T := T) (M := M) (N := N) a (d*b) I J K L H G := by
  rintro u hu v hv x hx f hf σ
  refine ⟨fun z lo hi => one u hu v hv x hx f hf σ z lo (by linarith),?_⟩
  have back := two v hv u hu x hx f hf
  obtain ⟨α,hu⟩ := hu
  obtain ⟨β,hv⟩ := hv
  obtain ⟨γ,hx⟩ := hx
  obtain ⟨δ,hf⟩ := hf
  by_cases eq : σ = α+β+γ-δ-2
  · subst σ
    let σ := α+β+γ-δ-2
    let m := P.h+R.h-M.h
    let n := P.h+Q.h-N.h
    have align₁ := aligned l m 0 (by simp [m]) (fun a => prodCoeff K L f v u x (σ-a) a)
      (fun _ z => by rw [prodCoeff,z,map_zero,map_zero])
    have align₂ := aligned g n 0 (by simp [n]) (fun a => iterCoeff H G f u v x a (σ-a))
      (fun _ z => by rw [iterCoeff,z,map_zero,LinearMap.zero_apply,map_zero])
    refine extend_inner align₁ align₂ ?_ ?_ (d*b)
      (reverse_near su p q r s l h g c hu hv hx hf b d swap (back _))
    · convert product_regular su.c2Cofinite q p r s hv hu hx f σ (m-1) k l using 1
      funext j
      ring_nf
    · convert iterate_regular su.c2Cofinite p q r s hu hv hx f σ (n-1) h g using 1
      funext j
      ring_nf
  have t (a : ℂ) := prodCoeff_eq_zero_of_ne k l hv hu hx hf
    (show (σ-a)+a ≠ β+α+γ-δ-2 by rw [sub_add_cancel,add_comm β α];exact eq)
  have w (a : ℂ) := iterCoeff_eq_zero_of_ne h g hu hv hx hf
    (show a+(σ-a) ≠ α+β+γ-δ-2 by simpa using eq)
  simp [complete,t,w]

#print axioms checks_of_exterior
end MonsterRoute.Reflection.Single.Series
end
