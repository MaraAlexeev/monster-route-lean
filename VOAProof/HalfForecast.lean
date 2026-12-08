import HalfReturns
import ProbeResponses

/-! Predict the missing block coefficients using only three-point
returns. In any compatible half-twist the prediction is forced.
The cutoffs need not agree between two realizations. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V}

/-- For probe i fix a terminal scalar test, such as a functional on
the old block. The table B i gives the single-mode returns to it.
Its entry at the marked state and numerator is the separating probe. -/
structure Table (g : Aut V) (P : Probes I M) where
  B : I → A → ℤ → Dual ℂ M
  w : I → A
  j : I → ℕ
  m : I → ℤ
  phase : ∀ i, w i ∈ g.twistedEigenspace 2 (j i)
  parity : ∀ i, (m i + j i)%2 = 0
  marked : ∀ i, B i (w i) (m i) = P.p i

namespace Table
variable {P : Probes I M} (B : Table g P)

def agrees (T : TwistedModule g 2 M) : Prop :=
  ∀ i, ∃ f : Dual ℂ M, ∀ u k x, B.B i u k x = f (T.YM u k x)

/-- K=m+2d may be taken arbitrarily large in the allowed parity.
The v truncation bound is b. No unconstructed field appears here. -/
def predict (v : A) (q : ℤ) (x : M) (i : I) (d b : ℤ) : ℂ :=
  Finsupp.linearCombination ℂ (fun z : A × ℤ => B.B i z.1 z.2 x)
    (reducePair V Prod.mk (B.w i) v (B.m i+2*d) b (b-q).toNat (-d) q)

theorem forced {T : TwistedModule g 2 M} (h : B.agrees T)
    (v : A) (q : ℤ) (x : M) (i : I) (d b : ℤ)
    (wcut : ∀ k, B.m i+2*d ≤ k → T.YM (B.w i) k x = 0)
    (vcut : ∀ k, b ≤ k → T.YM v k x = 0) :
    B.predict v q x i d b = P.p i (T.YM v q x) := by
  obtain ⟨f,e⟩ := h i
  have t := pair_forced T (fun z : A × ℤ => B.B i z.1 z.2) Prod.mk f e (B.phase i)
    v x (B.m i+2*d) b (by have := B.parity i; omega) wcut vcut (b-q).toNat (-d) q (by omega)
  rw [show -d*2+(B.m i+2*d) = B.m i by ring,← e,B.marked] at t
  have eval (r : (A × ℤ) →₀ ℂ) : Finsupp.linearCombination ℂ (fun z : A × ℤ => B.B i z.1 z.2 x) r =
      (Finsupp.linearCombination ℂ (fun z : A × ℤ => B.B i z.1 z.2) r) x := by
    simp [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply]
  exact (eval _).trans t

/-- Agreement on all single returns determines every moving mode.
Neither column is assumed simple. -/
theorem unique {T U : TwistedModule g 2 M} (h : B.agrees T) (t : B.agrees U) : T.YM = U.YM := by
  apply LinearMap.ext
  intro v
  funext q
  apply LinearMap.ext
  intro x
  apply P.ext
  intro i
  obtain ⟨a,ha⟩ := T.truncation (B.w i) x
  obtain ⟨b,hb⟩ := U.truncation (B.w i) x
  obtain ⟨c,hc⟩ := T.truncation v x
  obtain ⟨d,hd⟩ := U.truncation v x
  let k := max 0 (max a b - B.m i)
  exact (B.forced h v q x i k (max c d) (fun r l => ha r (by unfold k at l; omega))
    (fun r l => hc r (by omega))).symm.trans
    (B.forced t v q x i k (max c d) (fun r l => hb r (by unfold k at l; omega))
      (fun r l => hd r (by omega)))

/-- No cutoffs need be named in a test. Each return is eventually
constant when both integer bounds grow independently. -/
def predicts (R : Responses P A) : Prop :=
  ∀ v q x i, ∃ d b : ℤ, ∀ d' ≥ d, ∀ b' ≥ b, B.predict v q x i d' b' = R.value v q x i

theorem realizes_oracle {T : TwistedModule g 2 M} (h : B.agrees T)
    {R : Responses P A} (r : B.predicts R) : T.YM = R.field := by
  apply LinearMap.ext
  intro v
  funext q
  apply LinearMap.ext
  intro x
  apply P.ext
  intro i
  obtain ⟨a,ha⟩ := T.truncation (B.w i) x
  obtain ⟨b,hb⟩ := T.truncation v x
  obtain ⟨d,c,e⟩ := r v q x i
  let k := max d (max 0 (a-B.m i))
  rw [R.single,← e k (by unfold k; omega) (max c b) (le_max_left _ _)]
  exact (B.forced h v q x i k (max c b) (fun m l => ha m (by unfold k at l; omega))
    (fun m l => hb m (by omega))).symm

#print axioms unique
#print axioms realizes_oracle
end Table
end MonsterRoute.Fractional.Column
