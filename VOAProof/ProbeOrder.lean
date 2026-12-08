import HalfWeak
import ProbeObserved

/-! A single ordered numerical test replaces all Jacobi comparisons.
Each pair, input and first phase needs only one common outer numerator.
Only the two exponents l,m and the scalar probe vary in the test. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module Boundary
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {P : Probes I M}
    (R : Responses P A)

def SingleOrder (g : Aut V) : Prop :=
  ∀ j u, u ∈ g.twistedEigenspace 2 j → ∀ v x, ∃ K : ℤ, (K+j)%2 = 0 ∧
    ∀ l m t, (∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
        R.twice u (l*2+K-i*2) v (m+i*2) x t) =
      ∑ᶠ i : ℕ, cbinom ((K:ℂ)/2) i • R.value (V.smul u (l+i) v) (K+m-i*2) x t

theorem reads_order (tr : Trunc R.field) (u v : A) (x : M) (l k m : ℤ) :
    forward R.field u v x l k m = Boundary.iterate V R.field u v x l k m ↔
      ∀ t, (∑ᶠ i : ℤ, (negOnePow i * cbz l i) • R.twice u (l*2+k-i*2) v (m+i*2) x t) =
        ∑ᶠ i : ℕ, cbinom ((k:ℂ)/2) i • R.value (V.smul u (l+i) v) (k+m-i*2) x t := by
  rw [show ∀ x y, x = y ↔ ∀ i, P.p i x = P.p i y from
    fun _ _ => ⟨fun h i => congrArg _ h,P.ext⟩]
  apply forall_congr'
  intro t
  unfold forward Boundary.iterate
  rw [map_finsum _ (ordered_fin R.field tr _ _ _ _ _ _),map_finsum _ (right_fin V R.field _ _ _ _ _ _)]
  simp only [ordered,right,map_smul,R.double,R.single]

structure Test (g : Aut V) (R : Responses P A) where
  unit : ∀ k x i, R.value V.vacuum k x i = if k = -2 then P.p i x else 0
  cut : ∀ u x, ∃ K : ℤ, ∀ k, K ≤ k → ∀ i, R.value u k x i = 0
  support : ∀ j u, u ∈ g.twistedEigenspace 2 j →
    ∀ k : ℤ, (k+j)%2 ≠ 0 → ∀ x i, R.value u k x i = 0
  order : SingleOrder R g
  weight : ℂ → Submodule ℂ M
  internal : DirectSum.IsInternal weight
  finite : ∀ a, FiniteDimensional ℂ (weight a)
  grid : ∀ a, weight a ≠ ⊥ → ∃ k : ℕ, a = (k:ℂ)/2
  energy : ∀ a x, x ∈ weight a → ∀ i, R.value V.conformalVector 2 x i = a * P.p i x

variable {R}
namespace Test
variable (H : Test g R)
include H in
theorem assoc : Assoc g R.field := by
  have tr : Trunc R.field := by
    intro u x
    obtain ⟨k,h⟩ := H.cut u x
    exact ⟨k,fun m hm => P.sep _ (fun i => (R.single _ _ _ _).trans (h m hm i))⟩
  refine ⟨?_,tr,?_,?_⟩
  · intro k x
    apply P.ext
    intro i
    rw [R.single,H.unit]
    split <;> simp
  · intro j u hu k p
    exact LinearMap.ext (fun x => P.sep _ (fun i => (R.single _ _ _ _).trans (H.support j u hu k p x i)))
  · intro j u hu v x
    obtain ⟨K,p,h⟩ := H.order j u hu v x
    exact ⟨K,p,fun l m => (reads_order R tr _ _ _ _ _ _).mpr (h l m)⟩

def laws (per : g^2 = 1) : Laws g R where
  unit := H.unit
  cut := H.cut
  support := H.support
  scalar_jacobi := by
    intro j u hu v x l k m p t
    have e := congrArg (P.p t) (show (∑ᶠ i, left R.field u v x l k m i) =
      ∑ᶠ i, right V R.field u v x l k m i from full H.assoc per hu v x l k m p)
    rw [map_finsum _ (left_fin R.field H.assoc.cut _ _ _ _ _ _),
      map_finsum _ (right_fin V R.field _ _ _ _ _ _)] at e
    simpa only [left,right,map_smul,map_sub,R.double,R.single] using e
  weight := H.weight
  internal := H.internal
  finite := H.finite
  grid := H.grid
  energy := H.energy

#print axioms laws
end Test
end MonsterRoute.Fractional.Column
