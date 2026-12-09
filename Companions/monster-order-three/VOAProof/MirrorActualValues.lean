import MirrorTableExists
import VOA.Classification.COne.AssociativityFinal

/-! Read LeanVOA's analytic associativity theorem in complete mode sums.
The inner variable lies on one descending half-line even when the other
insertion is a descendant. The proof uses its actual output weight. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.Huang.FusionTop VOA.Huang VOA.Huang.MatrixCoeff VOA.Huang.AssocTarget Channels
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}
    {I : IntertwiningModes P.carrier T.carrier S.carrier}
    {J : IntertwiningModes Q.carrier R.carrier T.carrier}
    {H : IntertwiningModes N.carrier R.carrier S.carrier}
    {G : IntertwiningModes P.carrier Q.carrier N.carrier}

theorem descending (j : IsIntertwiningOperator Q.isMod R.isMod T.isMod J)
    {v : Q.carrier} {x : R.carrier} {β γ : ℂ}
    (hv : v ∈ Q.isMod.weight β) (hx : x ∈ R.isMod.weight γ)
    (a : ℂ) (e : J a v x ≠ 0) : ∃ k : ℕ, a = β+γ-1-T.h-k := by
  have m := mem_weight j hv hx a
  obtain ⟨k,h⟩ := T.isLow _ (fun z => e (by rwa [z,Submodule.mem_bot] at m))
  exact ⟨k,by linear_combination -h⟩

theorem product_value (j : IsIntertwiningOperator Q.isMod R.isMod T.isMod J)
    {v : Q.carrier} {x : R.carrier} {β γ : ℂ}
    (hv : v ∈ Q.isMod.weight β) (hx : x ∈ R.isMod.weight γ)
    (I : IntertwiningModes P.carrier T.carrier S.carrier)
    (f : S.carrier →ₗ[ℂ] ℂ) (u : P.carrier) (σ z : ℂ) :
    prodValue I J f u v x σ (β+γ-1-T.h) z 1 =
      complete (fun a => prodCoeff I J f u v x a (σ-a)) z := by
  let p := β+γ-1-T.h
  have inj : Function.Injective (fun k : ℕ => σ-p+k) := by intro a b e;simpa using e
  have h : Function.support (fun a => prodCoeff I J f u v x a (σ-a) * z^(-a-1)) ⊆
      Set.range (fun k : ℕ => σ-p+k) := by
    intro a e
    obtain ⟨k,t⟩ := descending j hv hx (σ-a) (fun h => e (by simp [prodCoeff,h]))
    exact ⟨k,by unfold p;linear_combination t⟩
  unfold complete prodValue
  rw [← inj.tsum_eq h]
  refine tsum_congr fun k => ?_
  dsimp only [p,Function.comp_apply]
  rw [Complex.one_cpow,mul_one,show σ-(σ-(β+γ-1-T.h)+k) = β+γ-1-T.h-k by ring]

theorem reverse_value (j : IsIntertwiningOperator Q.isMod R.isMod T.isMod J)
    {v : Q.carrier} {x : R.carrier} {β γ : ℂ}
    (hv : v ∈ Q.isMod.weight β) (hx : x ∈ R.isMod.weight γ)
    (I : IntertwiningModes P.carrier T.carrier S.carrier)
    (f : S.carrier →ₗ[ℂ] ℂ) (u : P.carrier) (σ z : ℂ) :
    prodValue I J f u v x σ (β+γ-1-T.h) 1 z =
      complete (fun a => prodCoeff I J f u v x (σ-a) a) z := by
  let p := β+γ-1-T.h
  have inj : Function.Injective (fun k : ℕ => p-k) := by intro a b e;simpa using e
  have h : Function.support (fun a => prodCoeff I J f u v x (σ-a) a * z^(-a-1)) ⊆
      Set.range (fun k : ℕ => p-k) := by
    intro a e
    obtain ⟨k,t⟩ := descending j hv hx a (fun h => e (by simp [prodCoeff,h]))
    exact ⟨k,t.symm⟩
  unfold complete prodValue
  rw [← inj.tsum_eq h]
  refine tsum_congr fun k => ?_
  dsimp only [p,Function.comp_apply]
  rw [Complex.one_cpow,mul_one,show σ-(β+γ-1-T.h-k) = σ-(β+γ-1-T.h)+k by ring]

theorem iterate_value (g : IsIntertwiningOperator P.isMod Q.isMod N.isMod G)
    {u : P.carrier} {v : Q.carrier} {α β : ℂ}
    (hu : u ∈ P.isMod.weight α) (hv : v ∈ Q.isMod.weight β)
    (H : IntertwiningModes N.carrier R.carrier S.carrier)
    (f : S.carrier →ₗ[ℂ] ℂ) (x : R.carrier) (σ z : ℂ) :
    iterValue H G f u v x σ (α+β-1-N.h) z 1 =
      complete (fun a => iterCoeff H G f u v x a (σ-a)) z := by
  let p := α+β-1-N.h
  have inj : Function.Injective (fun k : ℕ => p-k) := by intro a b e;simpa using e
  have h : Function.support (fun a => iterCoeff H G f u v x a (σ-a) * z^(-a-1)) ⊆
      Set.range (fun k : ℕ => p-k) := by
    intro a e
    obtain ⟨k,t⟩ := descending g hu hv a (fun h => e (by simp [iterCoeff,h]))
    exact ⟨k,t.symm⟩
  unfold complete iterValue
  rw [← inj.tsum_eq h]
  refine tsum_congr fun k => ?_
  dsimp only [p,Function.comp_apply]
  rw [Complex.one_cpow,mul_one,show σ-(α+β-1-N.h-k) = σ-(α+β-1-N.h)+k by ring]

#print axioms product_value
#print axioms reverse_value
#print axioms iterate_value
end MonsterRoute.Reflection.Single.Series
end
