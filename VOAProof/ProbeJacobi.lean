import ProbeResponses
import HalfQuotient

/-! A scalar Jacobi test using finite contractions. The hypotheses
involve the terminal probes and their numerical responses. Once
verified, they construct an actual half-twisted action. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {P : Probes I M}

structure Laws (g : Aut V) (R : Responses P A) where
  unit : ∀ k x i, R.value V.vacuum k x i = if k = -2 then P.p i x else 0
  cut : ∀ u x, ∃ K : ℤ, ∀ k, K ≤ k → ∀ i, R.value u k x i = 0
  support : ∀ j u, u ∈ g.twistedEigenspace 2 j →
    ∀ k : ℤ, (k+j)%2 ≠ 0 → ∀ x i, R.value u k x i = 0
  scalar_jacobi : ∀ j u, u ∈ g.twistedEigenspace 2 j → ∀ v x (l k m : ℤ), (k+j)%2 = 0 → ∀ t,
    (∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
      (R.twice u (l*2+k-i*2) v (m+i*2) x t -
        negOnePow l • R.twice v (l*2+m-i*2) u (k+i*2) x t)) =
    ∑ᶠ i : ℕ, cbinom ((k:ℂ)/2) i • R.value (V.smul u (l+i) v) (k+m-i*2) x t
  weight : ℂ → Submodule ℂ M
  internal : DirectSum.IsInternal weight
  finite : ∀ a, FiniteDimensional ℂ (weight a)
  grid : ∀ a, weight a ≠ ⊥ → ∃ k : ℕ, a = (k:ℂ)/2
  energy : ∀ a x, x ∈ weight a → ∀ i, R.value V.conformalVector 2 x i = a * P.p i x

namespace Laws
variable {R : Responses P A} (L : Laws g R)

include L in
theorem truncates : Trunc R.field := by
  intro u x
  obtain ⟨k,h⟩ := L.cut u x
  exact ⟨k,fun m hm => P.sep _ (fun i => (R.single _ _ _ _).trans (h m hm i))⟩

include L in
theorem full_jacobi (j u) (hu : u ∈ g.twistedEigenspace 2 j) (v x) (l k m : ℤ)
    (hk : (k+j)%2 = 0) : identity V R.field u v x l k m := by
  apply P.ext
  intro t
  rw [map_finsum (P.p t) (left_fin R.field L.truncates u v x l k m),
      map_finsum (P.p t) (right_fin V R.field u v x l k m)]
  simpa only [left,right,map_sub,map_smul,R.double,R.single] using L.scalar_jacobi j u hu v x l k m hk t

def twist : TwistedModule g 2 M where
  YM := R.field
  vacuum_YM := by
    intro k
    apply LinearMap.ext
    intro x
    apply P.ext
    intro i
    rw [R.single,L.unit]
    norm_num only [Nat.cast_ofNat]
    split <;> simp
  truncation := L.truncates
  support := by
    intro j u hu k hk
    apply LinearMap.ext
    intro x
    exact P.sep _ (fun i => (R.single _ _ _ _).trans (L.support j u hu k
      (by simpa only [Nat.cast_ofNat] using hk) x i))
  jacobi := by
    intro j u hu v x l k m hk
    norm_num only [Nat.cast_ofNat] at hk
    simpa only [identity,left,right,Nat.cast_ofNat] using L.full_jacobi j u hu v x l k m hk
  weight := L.weight
  isInternal := L.internal
  L0_weight := fun a x h => P.ext (fun i => by
    rw [map_smul,smul_eq_mul,R.single,Nat.cast_ofNat,L.energy _ _ h])
  finrank := L.finite
  boundedBelow := by
    refine ⟨0,fun a h => ?_⟩
    obtain ⟨k,rfl⟩ := L.grid a h
    rw [show (k:ℂ)/2 = (((k:ℝ)/2):ℝ) by push_cast; rfl,Complex.ofReal_re]
    positivity

#print axioms twist
end Laws
end MonsterRoute.Fractional.Column
