import SlideResidue

/-! Bounds used when three insertions meet. For a nested product,
the inner mode has an upper cutoff. Below it there are only finitely
many inner states in the sum. Take the largest of their outer cutoffs. -/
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


theorem uniform {d : ℕ} {P : ℕ → ℤ → Prop}
    (h : ∀ i, ∃ b : ℤ, ∀ k ≥ b, P i k) :
    ∃ b : ℤ, ∀ i < d, ∀ k ≥ b, P i k := by
  choose a ha using h
  refine ⟨(Finset.range (d+1)).sup' ⟨0,by simp⟩ a,fun i hi k hk =>
    ha i k ((Finset.le_sup' a (Finset.mem_range.mpr (by omega : i < d+1))).trans hk)⟩

theorem grid (i : ℕ) : (i:ℤ) ≤ i*n :=
  le_mul_of_one_le_right (by omega) (by have := NeZero.pos n; omega)

theorem shift_ratio (k d : ℤ) : ((k+d*n:ℤ):ℂ)/n = (k:ℂ)/n+d := by
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne n)]

theorem below (H : Reads n g Y f) (w : A) (h : ℤ) :
    ∃ d : ℕ, ∀ i ≥ d, ∀ x, f (Y w (h-i*n) x) = 0 := by
  obtain ⟨b,hb⟩ := H.low w
  exact ⟨(h-b+1).toNat,fun i hi => hb _ (by have := grid (n := n) i; omega)⟩

theorem above (H : Reads n g Y f) (v : A) (x : M) (m : ℤ) :
    ∃ d : ℕ, ∀ i ≥ d, Y v (m+i*n) x = 0 := by
  obtain ⟨b,hb⟩ := H.cut v x
  exact ⟨(b-m).toNat,fun i hi => hb _ (by have := grid (n := n) i; omega)⟩

theorem high (V : VertexOperatorAlgebra A) (u v : A) (a : ℤ) :
    ∃ d : ℕ, ∀ i ≥ d, V.smul u (a+i) v = 0 := by
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  exact ⟨(b-a).toNat,fun i hi => hb _ (by omega)⟩

theorem nested (V : VertexOperatorAlgebra A) (u v w : A) (a b : ℤ) :
    ∃ d : ℕ, ∀ i j : ℕ, d ≤ i ∨ d ≤ j →
      V.smul u (b+j-i) (V.smul v (a+i) w) = 0 := by
  obtain ⟨r,hr⟩ := high V v w a
  obtain ⟨s,hs⟩ := uniform (d := r) (P := fun i k => V.smul u k (V.smul v (a+i) w) = 0)
    (fun i => V.toPreVertexAlgebra.smul_eventually_zero _ _)
  refine ⟨r+(s-b).toNat,fun i j h => ?_⟩
  by_cases e : i < r
  · exact hs i e _ (by omega)
  rw [hr _ (by omega),V.smul_zero_right]

theorem iterated (V : VertexOperatorAlgebra A) (u v w : A) (a b : ℤ) :
    ∃ d : ℕ, ∀ i j : ℕ, d ≤ i ∨ d ≤ j →
      V.smul (V.smul u (a+i) v) (b+j-i) w = 0 := by
  obtain ⟨r,hr⟩ := high V u v a
  obtain ⟨s,hs⟩ := uniform (d := r) (P := fun i k => V.smul (V.smul u (a+i) v) k w = 0)
    (fun i => V.toPreVertexAlgebra.smul_eventually_zero _ _)
  refine ⟨r+(s-b).toNat,fun i j h => ?_⟩
  by_cases e : i < r
  · exact hs i e _ (by omega)
  rw [hr _ (by omega),V.smul_zero_left]

def wrap (n : ℕ) (a b h k m : ℤ) (F : ℤ → ℤ → ℤ → N) :=
  J a (-1) (fun i => J b (-1) (fun j => F (h-((i+j:ℕ):ℤ)*n) (k+i*n) (m+j*n)))

def view (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N) (w : A) (h : ℤ) :=
  f.comp (Y w h)

theorem reverse_wrap (H : Reads n g Y f) (w : A) (a b h k m : ℤ)
    (F : (M →ₗ[ℂ] N) → ℤ → ℤ → N) (z : ∀ k m, F 0 k m = 0) :
    wrap n a b h k m (fun t i j => F (view Y f w t) j i) =
      wrap n b a h m k (fun t j i => F (view Y f w t) j i) := by
  obtain ⟨d,hd⟩ := below H w h
  let G := fun i j : ℕ => F (view Y f w (h-((i+j:ℕ):ℤ)*n)) (m+j*n) (k+i*n)
  have cut : Boxed d G := by
    intro i j hi
    have e : view Y f w (h-((i+j:ℕ):ℤ)*n) = 0 :=
      LinearMap.ext (hd _ (by omega : d ≤ i+j))
    unfold G
    rw [e,z]
  unfold wrap
  refine (swap a (-1) b (-1) cut).trans (Jet.congr fun j => Jet.congr fun i => ?_)
  unfold G
  rw [add_comm i j]

#print axioms nested
#print axioms reverse_wrap
end MonsterRoute.Fractional.Residue
end
