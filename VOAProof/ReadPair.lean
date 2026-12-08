import FractionalIterate

/-! Read two consecutive modes from projected single modes, for
every positive denominator. The terminal map may be vector-valued.
A single growing cutoff suffices for both inputs. -/
noncomputable section
namespace MonsterRoute.Fractional.Recovery
open VOA VOA.VertexOperatorAlgebra Module Filter
set_option maxHeartbeats 1600000
variable {A B M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra B} {z : Aut W} {n : ℕ}

def width (a b l q : ℤ) : ℕ :=
  (a-l).toNat + (b-q).toNat

/-- Eliminate the second mode by raising its numerator until it
vanishes. Each leaf uses one product in W and one known return. -/
def expand (W : VertexOperatorAlgebra B) (n : ℕ) (R : B → ℤ → A) (u v : B) (a K b : ℤ) :
    ℕ → ℤ → ℤ → A
  | 0, _, _ => 0
  | d+1, l, q =>
    if b ≤ q then 0 else
    (∑ i ∈ Finset.range (width a b l q + 1),
      cbinom ((K:ℂ)/n) i • R (W.smul u (l+i) v) (K+q-i*n)) -
    ∑ i ∈ Finset.range (width a b l q),
      Fractional.coeff l (i+1) • expand W n R u v a K b d (l-(i+1:ℕ)) (q+(i+1:ℕ)*n)

theorem forced (pos : 0 < n) (T : TwistedModule z n M) (f : M →ₗ[ℂ] A) (x : M)
    {R : B → ℤ → A} (ret : ∀ w k, R w k = f (T.YM w k x))
    {j u} (hu : u ∈ z.twistedEigenspace n j) (v : B) (a K b : ℤ) (prod : ∀ k ≥ a, W.smul u k v = 0)
    (phase : (K+j)%n = 0) (cu : ∀ k ≥ K, T.YM u k x = 0)
    (cv : ∀ k ≥ b, T.YM v k x = 0) (d : ℕ) (l q : ℤ) (large : b ≤ q+d) :
    expand W n R u v a K b d l q = f (T.YM u (l*n+K) (T.YM v q x)) := by
  have ge (i : ℕ) : (i:ℤ) ≤ i*n := by
    exact le_mul_of_one_le_right (by omega) (by omega)
  induction d generalizing l q with
  | zero => rw [expand,cv _ (by omega),map_zero,map_zero]
  | succ d ih =>
    rw [expand]
    split
    · rename_i high
      rw [cv _ high,map_zero,map_zero]
    have eq := finite_iterate T hu v x l K q phase (width a b l q)
      cu (fun i hi => cv _ (by have := ge i; unfold width at hi; omega))
      (fun i hi => prod _
        (by unfold width at hi; omega))
    rw [eq,map_sub,map_sum,map_sum]
    simp only [map_smul,ret]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ _ (by have := ge (i+1); omega),
      show (l-((i+1:ℕ):ℤ))*n+K = l*n+K-((i+1:ℕ):ℤ)*n by ring]

open Classical in
def eventual (f : ℤ → A) : A :=
  if h : ∃ a, ∀ᶠ t in atTop, f t = a then h.choose else 0

omit [Module ℂ A] in
theorem eventual_eq {f : ℤ → A} {a : A} (h : ∀ᶠ t in atTop, f t = a) : eventual f = a := by
  have e : ∃ a, ∀ᶠ t in atTop, f t = a := ⟨a,h⟩
  rw [eventual,dite_eq_left e]
  obtain ⟨_,b,c⟩ := (e.choose_spec.and h).exists
  exact b.symm.trans c

def readPair (W : VertexOperatorAlgebra B) (n j : ℕ) (R : B → ℤ → A)
    (u v : B) (m q : ℤ) : A :=
  if (m+j)%n = 0 then eventual (fun t =>
    expand W n R u v (W.toPreVertexAlgebra.smul_eventually_zero u v).choose (m+t*n) t (t-q).toNat (-t) q) else 0

theorem read_pair (pos : 0 < n) (T : TwistedModule z n M) (f : M →ₗ[ℂ] A) (x : M)
    {R : B → ℤ → A} (ret : ∀ w k, R w k = f (T.YM w k x))
    {j u} (hu : u ∈ z.twistedEigenspace n j) (v : B) (m q : ℤ) :
    readPair W n j R u v m q = f (T.YM u m (T.YM v q x)) := by
  rw [readPair]
  split
  next phase =>
    obtain ⟨a,ha⟩ := T.truncation u x
    obtain ⟨b,hb⟩ := T.truncation v x
    apply eventual_eq
    filter_upwards [eventually_ge_atTop (max 0 (max (a-m) b))] with t ht
    have ge : t ≤ t*(n:ℤ) := le_mul_of_one_le_right (by omega) (by omega)
    have mod : (m+t*n+(j:ℤ))%n = 0 := by
      rw [show m+t*n+(j:ℤ) = m+j+t*n by ring,Int.add_mul_emod_self_right,phase]
    rw [forced pos T f x ret hu v _ _ _ (W.toPreVertexAlgebra.smul_eventually_zero u v).choose_spec mod (fun k h => ha k (by omega))
      (fun k h => hb k (by omega)) _ _ _ (by omega),show -t*(n:ℤ)+(m+t*n) = m by ring]
  next miss =>
    rw [T.support j u hu m miss,LinearMap.zero_apply,map_zero]

#print axioms read_pair
end MonsterRoute.Fractional.Recovery
end
