import TwistIterate
import HalfInterpolation

/-! A finite evaluation of two half-twisted modes against a terminal
functional. The only leaves are single-mode returns. The recursion
operates on the acting VOA and free formal probes, before any column
action has been constructed. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A)

def stop (u v : A) : ℤ := Classical.choose (V.toPreVertexAlgebra.smul_eventually_zero u v)

def width (u v : A) (b l q : ℤ) : ℕ := (stop V u v - l).toNat + (b-q).toNat

/-- The slot `leaf w r` names the prescribed one-mode return at w,r.
The depth is bounded by the number of possible upward shifts of q. -/
def reducePair (leaf : A → ℤ → I) (u v : A) (K b : ℤ) :
    ℕ → ℤ → ℤ → (I →₀ ℂ)
  | 0, _, _ => 0
  | d+1, l, q =>
    if b ≤ q then 0 else
    (∑ i ∈ Finset.range (width V u v b l q + 1),
      cbinom ((K:ℂ)/2) i • Finsupp.single (leaf (V.smul u (l+i) v) (K+q-i*2)) (1:ℂ)) -
    ∑ i ∈ Finset.range (width V u v b l q),
      Twist.coeff l (i+1) • reducePair leaf u v K b d (l-(i+1:ℕ)) (q+(i+1:ℕ)*2)

variable {V} {g : Aut V} (T : TwistedModule g 2 M)

/-- An actual twisted module necessarily has these two-mode coefficients.
A test can be any projection to the old block followed by any functional. -/
theorem pair_forced (P : I → Dual ℂ M) (leaf : A → ℤ → I) (f : Dual ℂ M)
    (returns : ∀ w r x, P (leaf w r) x = f (T.YM w r x))
    {j u} (hu : u ∈ g.twistedEigenspace 2 j) (v : A) (x : M) (K b : ℤ)
    (phase : (K+j)%2 = 0)
    (cutU : ∀ m, K ≤ m → T.YM u m x = 0)
    (cutV : ∀ m, b ≤ m → T.YM v m x = 0)
    (d : ℕ) (l q : ℤ) (large : b ≤ q+d) :
    (Finsupp.linearCombination ℂ P (reducePair V leaf u v K b d l q)) x =
      f (T.YM u (l*2+K) (T.YM v q x)) := by
  induction d generalizing l q with
  | zero =>
    rw [reducePair,map_zero,LinearMap.zero_apply,cutV _ (by omega),map_zero,map_zero]
  | succ d ih =>
    rw [reducePair]
    split
    · rename_i high
      rw [map_zero,LinearMap.zero_apply,cutV _ high,map_zero,map_zero]
    have eq := Twist.finite_iterate T hu v x l K q phase (width V u v b l q)
      cutU (fun i hi => cutV _ (by unfold width at hi; omega))
      (fun i hi => Classical.choose_spec (V.toPreVertexAlgebra.smul_eventually_zero u v) _
        (show stop V u v ≤ l+i by unfold width at hi; omega))
    rw [eq]
    simp only [map_sub,map_sum,map_smul,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      Finsupp.linearCombination_single,one_smul,returns]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ _ (by omega),show (l-((i+1:ℕ):ℤ))*2+K = l*2+K-((i+1:ℕ):ℤ)*2 by ring]

#print axioms pair_forced
end MonsterRoute.Fractional.Column
