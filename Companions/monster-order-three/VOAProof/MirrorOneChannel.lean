import MirrorActualValues

/-! Reduce the exterior comparison to one scalar test per channel.
LeanVOA gives a finite sum independent of all test vectors. Each
summand uses a simple intermediate module. In a multiplicity-one
channel every such iterate is a scalar multiple of the chosen one. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.Huang VOA.Huang.MatrixCoeff VOA.Huang.AssocTarget Channels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}
    {I : IntertwiningModes P.carrier T.carrier S.carrier}
    {J : IntertwiningModes Q.carrier R.carrier T.carrier}
    {H : IntertwiningModes N.carrier R.carrier S.carrier}
    {G : IntertwiningModes P.carrier Q.carrier N.carrier}

def OneChannel (H : IntertwiningModes N.carrier R.carrier S.carrier)
    (G : IntertwiningModes P.carrier Q.carrier N.carrier) : Prop :=
  ∀ Z : LWModule U, Z.IsIrreducibleLW →
    ∀ (D : IntertwiningOperator Z.isMod R.isMod S.isMod)
      (C : IntertwiningOperator P.isMod Q.isMod Z.isMod),
    ∃ c : ℂ, ∀ a b u v x, D.1 b (C.1 a u v) x = c • H b (G a u v) x

variable (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW) (t : T.IsIrreducibleLW)
    (i : IsIntertwiningOperator P.isMod T.isMod S.isMod I)
    (j : IsIntertwiningOperator Q.isMod R.isMod T.isMod J)
    (h : IsIntertwiningOperator N.isMod R.isMod S.isMod H)
    (g : IsIntertwiningOperator P.isMod Q.isMod N.isMod G)
    (single : OneChannel (P := P) (Q := Q) (R := R) (S := S) (N := N) H G)
include su p q r s t i j h g single

theorem common_scalar :
    ∃ d : ℂ, ∀ u ∈ vectors P, ∀ v ∈ vectors Q, ∀ x ∈ vectors R, ∀ f ∈ dual S, ∀ σ,
      ∀ z : ℝ, 1 < z → z < 2 →
      complete (fun a => prodCoeff I J f u v x a (σ-a)) z =
        d * complete (fun a => iterCoeff H G f u v x a (σ-a)) ((z:ℂ)-1) := by
  classical
  obtain ⟨m,Z,simple,D,C,hd,hc,reassoc⟩ :=
    Classification.COne.associativityInput_of_stronglyRational_pbw su P Q R S T p q r s t I J i j
  choose c e using fun l => single (Z l) (simple l) ⟨D l,hd l⟩ ⟨C l,hc l⟩
  refine ⟨∑ l, c l,?_⟩
  rintro u ⟨α,hu⟩ v ⟨β,hv⟩ x ⟨γ,hx⟩ f ⟨δ,hf⟩ σ z lo hi
  by_cases eq : σ = α+β+γ-δ-2
  · subst σ
    have a := reassoc α β γ δ u v x f hu hv hx hf z 1 (by linarith) (by linarith)
    rw [Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_one] at a
    rw [← product_value j hv hx,a,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [iterate_value (hc l) hu hv]
    unfold complete
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp only [iterCoeff,Function.comp_apply]
    have b : ∀ a b u v x, D l b (C l a u v) x = c l • H b (G a u v) x := e l
    rw [b,map_smul,smul_eq_mul,mul_assoc]
  have a (k : ℂ) := prodCoeff_eq_zero_of_ne i j hu hv hx hf
    (show k+(σ-k) ≠ α+β+γ-δ-2 by simpa using eq)
  have b (k : ℂ) := iterCoeff_eq_zero_of_ne h g hu hv hx hf
    (show k+(σ-k) ≠ α+β+γ-δ-2 by simpa using eq)
  simp [complete,a,b]

theorem one_test (a : ℂ)
    (test : ∃ u ∈ vectors P, ∃ v ∈ vectors Q, ∃ x ∈ vectors R, ∃ f ∈ dual S, ∃ σ,
      ∃ z : ℝ, 1 < z ∧ z < 2 ∧
      complete (fun k => iterCoeff H G f u v x k (σ-k)) ((z:ℂ)-1) ≠ 0 ∧
      a * complete (fun k => prodCoeff I J f u v x k (σ-k)) z =
        complete (fun k => iterCoeff H G f u v x k (σ-k)) ((z:ℂ)-1)) :
    ∀ u ∈ vectors P, ∀ v ∈ vectors Q, ∀ x ∈ vectors R, ∀ f ∈ dual S, ∀ σ,
      ∀ z : ℝ, 1 < z → z < 2 →
      a * complete (fun k => prodCoeff I J f u v x k (σ-k)) z =
        complete (fun k => iterCoeff H G f u v x k (σ-k)) ((z:ℂ)-1) := by
  obtain ⟨d,e⟩ := common_scalar su p q r s t i j h g single
  obtain ⟨u,hu,v,hv,x,hx,f,hf,σ,z,lo,hi,n,ok⟩ := test
  rw [e u hu v hv x hx f hf σ z lo hi,← mul_assoc] at ok
  have m : a*d = 1 := mul_right_cancel₀ n (ok.trans (one_mul _).symm)
  intro u hu v hv x hx f hf σ z lo hi
  rw [e u hu v hv x hx f hf σ z lo hi,← mul_assoc,m,one_mul]

#print axioms common_scalar
#print axioms one_test
end MonsterRoute.Reflection.Single.Series
end
