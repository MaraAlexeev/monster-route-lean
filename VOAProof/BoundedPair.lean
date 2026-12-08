import ReadPair

/-! A finite bilinear calculation on a pair of input weights.
The upper bounds are uniform on those weights. -/
noncomputable section
namespace MonsterRoute.Fractional.Recovery
open VOA VOA.VertexOperatorAlgebra Module Finset
set_option maxHeartbeats 1500000
variable {A B M X : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup X] [Module ℂ X]
    {W : VertexOperatorAlgebra B} {z : Aut W} {n : ℕ}

/-- For each numerator, R is the known return on the source row. -/
abbrev Single (B X A : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup X] [Module ℂ X] := ℤ → B →ₗ[ℂ] X →ₗ[ℂ] A

def expandMap (W : VertexOperatorAlgebra B) (n : ℕ) (R : Single B X A) (u : B) (a K b : ℤ) :
    ℕ → ℤ → ℤ → B →ₗ[ℂ] X →ₗ[ℂ] A
  | 0, _, _ => 0
  | d+1, l, q =>
    if b ≤ q then 0 else
    (∑ i ∈ range (width a b l q + 1),
      cbinom ((K:ℂ)/n) i • (R (K+q-i*n)).comp (mode (W.Y u) (l+i))) -
    ∑ i ∈ range (width a b l q),
      Fractional.coeff l (i+1) • expandMap W n R u a K b d (l-(i+1:ℕ)) (q+(i+1:ℕ)*n)

theorem eval_expand (R : Single B X A) (u v : B) (x : X) (a K b : ℤ) (d : ℕ) (l q : ℤ) :
    expandMap W n R u a K b d l q v x =
      expand W n (fun w k => R k w x) u v a K b d l q := by
  induction d generalizing l q with
  | zero => simp [expandMap,expand]
  | succ d ih =>
    rw [expandMap,expand]
    split
    · rfl
    · simp only [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,ih]
      rfl

/-- Shift the outer numerator into the truncation region without
changing its residue. -/
def bounded (W : VertexOperatorAlgebra B) (n j : ℕ) (R : Single B X A)
    (u : B) (a top b m q : ℤ) : B →ₗ[ℂ] X →ₗ[ℂ] A :=
  if (m+j)%n = 0 then
    let t := max 0 (top-m)
    expandMap W n R u a (m+t*n) b (b-q).toNat (-t) q
  else 0

theorem eval_bounded (pos : 0 < n) (T : TwistedModule z n M) (f : M →ₗ[ℂ] A)
    (R : Single B X A) (x : X) (y : M) (ret : ∀ w k, R k w x = f (T.YM w k y))
    {j u} (hu : u ∈ z.twistedEigenspace n j) (v : B) (a top b m q : ℤ)
    (prod : ∀ k ≥ a, W.smul u k v = 0)
    (cu : ∀ k ≥ top, T.YM u k y = 0) (cv : ∀ k ≥ b, T.YM v k y = 0) :
    bounded W n j R u a top b m q v x = f (T.YM u m (T.YM v q y)) := by
  rw [bounded]
  split
  next ph =>
    let t := max 0 (top-m)
    have ge : t ≤ t*(n:ℤ) := le_mul_of_one_le_right (by unfold t; omega) (by omega)
    have mod : (m+t*n+(j:ℤ))%n = 0 := by
      rw [show m+t*n+(j:ℤ) = m+j+t*n by ring,Int.add_mul_emod_self_right,ph]
    change expandMap W n R u a (m+t*n) b _ (-t) q v x = _
    rw [eval_expand,forced pos T f y (R := fun w k => R k w x) ret hu v _ _ _ prod mod
      (fun k h => cu k (by unfold t at *; omega)) cv _ _ _ (by omega),
      show -t*(n:ℤ)+(m+t*n) = m by ring]
  next miss => simp only [T.support j u hu m miss,LinearMap.zero_apply,map_zero]

theorem product_stop {u v d m} (du : u ∈ W.grading d) (mv : v ∈ W.grading m) :
    ∀ k ≥ d+m, W.smul u k v = 0 := by
  intro k hk
  have t := W.smul_mem_grading du mv k
  rwa [W.positivity _ (by omega),Submodule.mem_bot] at t

def bound (n : ℕ) (low : ℝ) (h : ℂ) (d : ℤ) : ℤ := ⌈(n:ℝ)*(h.re+d-low)⌉

theorem weight_stop (pos : 0 < n) (per : z^n = 1) (T : TwistedModule z n M)
    {low : ℝ} (below : ∀ w, T.weight w ≠ ⊥ → low ≤ w.re)
    {u d y h} (du : u ∈ W.grading d) (hy : y ∈ T.weight h) :
    ∀ k ≥ bound n low h d, T.YM u k y = 0 := by
  intro k hk
  by_contra ne
  have t := shifts T pos per du hy k
  have a := below _ (fun e => ne (e.le t))
  have nn : (0:ℝ) < n := by exact_mod_cast pos
  have b : (n:ℝ)*(h.re+d-low) ≤ k := (Int.ceil_le.mp hk)
  have c : h.re+d-low ≤ (k:ℝ)/n := (le_div_iff₀ nn).mpr (by rwa [mul_comm])
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.intCast_re,
    ← Complex.ofReal_natCast,Complex.div_ofReal_re] at a
  linarith

#print axioms eval_bounded
#print axioms weight_stop
end MonsterRoute.Fractional.Recovery
end
