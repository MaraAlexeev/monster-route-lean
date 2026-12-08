import TableWords

/-! Jacobi extends closure under singular products of the seeds
to closure under every mode on all words. Induct on the sum of
the two input weights. -/
noncomputable section
namespace MonsterRoute.Tables
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)
local notation "m" => act V W
local notation "vac" => (V.vacuum,W.vacuum)

variable {V W} {U : ℤ → Set (A × B)} {p q : ℤ} {x y : A × B}

theorem at_layer (S : Space) (h : x ∈ layer V W U p)
    (a : ∀ x ∈ U p, x ∈ S)
    (b : ∀ i j x y k, k < 0 → i < p → j < p → i+j-k-1 = p →
      x ∈ layer V W U i → y ∈ layer V W U j → m x k y ∈ S) : x ∈ S := by
  suffices t : x ∈ (if p = p then S else ⊤) by simpa using t
  apply cases_layer (fun i => if i = p then S else ⊤) _ _ h
  · intro i v hv
    split
    · subst i; exact a v hv
    trivial
  intro i j u v k neg lo hi hu hv
  split
  · next e => exact b i j u v k neg (by omega) (by omega) e hu hv
  trivial

theorem Seeds.closed (s : Seeds V W U)
    (sing : ∀ i j x y k, x ∈ U i → y ∈ U j → 0 ≤ k →
      m x k y ∈ layer V W U (i+j-k-1))
    (hx : x ∈ layer V W U p) (hy : y ∈ layer V W U q) (k : ℤ) :
    m x k y ∈ layer V W U (p+q-k-1) := by
  suffices step : ∀ n : ℕ, ∀ p q x y k, p+q < (n:ℤ) →
      x ∈ layer V W U p → y ∈ layer V W U q → m x k y ∈ layer V W U (p+q-k-1) from
    step (p+q).toNat.succ p q x y k (by omega) hx hy
  intro n
  induction n with
  | zero =>
    intro i j a b l small ha hb
    by_cases e : i < 0
    · rw [s.below ha e,zero_l]; exact Submodule.zero_mem _
    rw [s.below hb (by omega),zero_r]; exact Submodule.zero_mem _
  | succ n ih =>
    intro i j a b l small ha hb
    by_cases neg : l < 0
    · exact s.negative ha hb l neg
    let S := layer V W U (i+j-l-1)
    apply at_layer (S.comap (right V W b l)) ha
    · intro u hu
      have h : u ∈ layer V W U i := Word.atom hu
      apply at_layer (S.comap (left V W u l)) hb
      · exact fun v hv => sing i j u v l hu hv (by omega)
      intro r t v w d _ lo hi e hv hw
      apply commute S u v w l d
      · have z := ih i t u w l (by omega) h hw
        unfold S
        rw [show i+j-l-1 = r+(i+t-l-1)-d-1 by omega]
        exact ih _ _ _ _ _ (by omega) hv z
      intro c pos
      have z := ih i r u v c (by omega) h hv
      unfold S
      rw [show i+j-l-1 = (i+r-c-1)+t-(l+d-c)-1 by omega]
      exact ih _ _ _ _ _ (by omega) z hw
    intro r t v w d _ lo hi e hv hw
    apply expand S v w b d l
    · intro c pos
      have z := ih t j w b (l+c) (by omega) hw hb
      unfold S
      rw [show i+j-l-1 = r+(t+j-(l+c)-1)-(d-c)-1 by omega]
      exact ih _ _ _ _ _ (by omega) hv z
    intro c pos
    have z := ih r j v b c (by omega) hv hb
    unfold S
    rw [show i+j-l-1 = t+(r+j-c-1)-(d+l-c)-1 by omega]
    exact ih _ _ _ _ _ (by omega) hw z

#print axioms Seeds.closed
end MonsterRoute.Tables
