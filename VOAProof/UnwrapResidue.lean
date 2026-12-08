import ResidueBounds

/-! A polynomial or reciprocal power in each of the two differences
has constant coefficient one after its leading monomial is removed.
An identity tested with both factors therefore propagates from low
observer modes upwards. The exponents may change at every step. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}


theorem wrap_linear (H : Reads n g Y f) (w : A) (a b h k m : ℤ)
    (F G : (M →ₗ[ℂ] N) → ℤ → ℤ → N) (c : ℂ)
    (zf : ∀ i j, F 0 i j = 0) (zg : ∀ i j, G 0 i j = 0) :
    wrap n a b h k m (fun t i j => F (view Y f w t) i j - c • G (view Y f w t) i j) =
      wrap n a b h k m (fun t i j => F (view Y f w t) i j) -
      c • wrap n a b h k m (fun t i j => G (view Y f w t) i j) := by
  obtain ⟨d,hd⟩ := below H w h
  let R := fun (D : (M →ₗ[ℂ] N) → ℤ → ℤ → N) i j =>
    D (view Y f w (h-((i+j:ℕ):ℤ)*n)) (k+i*n) (m+j*n)
  have cut (D : (M →ₗ[ℂ] N) → ℤ → ℤ → N) (z : ∀ i j, D 0 i j = 0) : Boxed d (R D) := by
    intro i j e
    have eq : view Y f w (h-((i+j:ℕ):ℤ)*n) = 0 :=
      LinearMap.ext (hd _ (by omega : d ≤ i+j))
    unfold R
    rw [eq,z]
  have p := cut F zf
  have q := cut G zg
  change J a (-1) (fun i => J b (-1) (fun j => R F i j - c • R G i j)) =
    J a (-1) (fun i => J b (-1) (R F i)) - c • J a (-1) (fun i => J b (-1) (R G i))
  rw [← Jet.scale,← Jet.sub _ _ _ _ d
    (fun i h => by rw [show R F i = fun _ => 0 from funext (fun j => p _ _ (.inl h)),Jet.zero])
    (fun i h => by rw [show R G i = fun _ => 0 from funext (fun j => q _ _ (.inl h)),Jet.zero,smul_zero])]
  refine Jet.congr fun i => ?_
  rw [← Jet.scale,Jet.sub _ _ _ _ d (fun j h => p _ _ (.inr h))
    (fun j h => by rw [q i j (.inr h),smul_zero])]

/-- Only the two allowed progressions are needed. -/
theorem unwrap (H : Reads n g Y f) (w : A) (u v : A)
    (F : (M →ₗ[ℂ] N) → ℤ → ℤ → N) (z : ∀ i j, F 0 i j = 0)
    (test : ∀ h k m, Allowed g n u k → Allowed g n v m →
      ∃ a b, wrap n a b h k m (fun t i j => F (view Y f w t) i j) = 0)
    (h k m : ℤ) (ok : Allowed g n u k) (ov : Allowed g n v m) :
    F (view Y f w h) k m = 0 := by
  obtain ⟨s,hs⟩ := H.low w
  suffices ∀ d : ℕ, ∀ h < s+d, ∀ k m, Allowed g n u k → Allowed g n v m →
      F (view Y f w h) k m = 0 from this (h-s+1).toNat h (by omega) k m ok ov
  intro d
  induction d with
  | zero =>
    intro t lt i j _ _
    rw [show view Y f w t = 0 from LinearMap.ext (hs _ (by omega)),z]
  | succ d ih =>
    intro t lt i j ai bj
    obtain ⟨a,b,e⟩ := test t i j ai bj
    have drop (p q : ℕ) (nz : 0 < p+q) :=
      ih (t-((p+q:ℕ):ℤ)*n) (by have := grid (n := n) (p+q); omega)
        _ _ (ai.shift p) (bj.shift q)
    unfold wrap at e
    rw [leading _ _ (fun p hp => by
      exact (Jet.congr (fun q => drop p q (by omega))).trans (Jet.zero _ _)),
      leading _ _ (fun q hq => drop 0 q (by omega))] at e
    simpa using e

#print axioms unwrap
end MonsterRoute.Fractional.Residue
end
