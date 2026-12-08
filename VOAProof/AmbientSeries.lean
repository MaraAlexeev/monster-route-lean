import VOA.Huang.HKLRationalAssocSeries
import VOA.Modules.ZhuVermaAnArchVhatSkew
import VOA.Huang.Intertwining

/-! Jacobi gives the polynomial identity used in the positive real
association theorem. Compare LeanVOA 1.1, HKLRationalAssoc.assoc_rel
and OrbPos9Associativity. Here the base is arbitrary and no fusion
choice or rationality is used. -/
noncomputable section
namespace MonsterRoute.AmbientSeries
open VOA VOA.Huang.HKLRational
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

private theorem interval {V : Type} [AddCommGroup V] (f : ℤ → V) (k : ℕ)
    (neg : ∀ i, i < 0 → f i = 0) (pos : ∀ i : ℕ, k ≤ i → f i = 0) :
    ∑ᶠ i, f i = ∑ i ∈ Finset.range k, f i := by
  classical
  let e : ℕ ↪ ℤ := ⟨Nat.cast,Nat.cast_injective⟩
  rw [finsum_eq_sum_of_support_subset _ (s:=(Finset.range k).map e) ?_,Finset.sum_map]
  · rfl
  intro i ne
  have h : 0 ≤ i := le_of_not_gt fun lt => ne (neg i lt)
  have p : i.toNat < k := lt_of_not_ge fun ge => ne (by simpa [h] using pos i.toNat ge)
  exact Finset.mem_map.mpr ⟨_,Finset.mem_range.mpr p,Int.toNat_of_nonneg h⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : VertexOperatorAlgebra V)
  (a b x : V) (f : V →ₗ[ℂ] ℂ) (d : ℤ)

def prod (k : ℤ) := f (H.smul a (d-k) (H.smul b k x))
def iter (r : ℤ) := f (H.smul (H.smul a r b) (d-r) x)

theorem recurrence (K : ℕ) (cut : ∀ j : ℕ, H.smul a (K+j) x = 0)
    (B : ℤ) (bound : ∀ k, B ≤ k → H.smul b k x = 0) (r : ℤ) :
    ∑ j ∈ Finset.range (K+1), (K.choose j : ℂ) * iter H a b x f d (r+j) =
      ∑' j : ℕ, cbz (j-r-1) j * prod H a b x f d (d-K-r+j) := by
  have h := (adjointModule H).jacobi a b x r K (d-K-r)
  let m := (B-(d-K-r)).toNat
  change ∑ᶠ i : ℤ, (negOnePow i * cbz r i) •
      (H.smul a (r+K-i) (H.smul b (d-K-r+i) x) -
        negOnePow r • H.smul b (r+(d-K-r)-i) (H.smul a (K+i) x)) =
    ∑ᶠ i : ℤ, cbz K i • H.smul (H.smul a (r+i) b) (K+(d-K-r)-i) x at h
  rw [interval _ m (fun i hi => by rw [cbz_apply_neg _ hi,mul_zero,zero_smul])
      (fun j hj => by rw [cut,bound _ (by unfold m at hj;omega)];rw [H.toPreVertexAlgebra.smul_zero_right,H.toPreVertexAlgebra.smul_zero_right,smul_zero,sub_zero,smul_zero]),
    interval _ (K+1) (fun i hi => by rw [cbz_apply_neg _ hi,zero_smul])
      (fun j hj => by rw [cbz_lt (by positivity) (by omega),zero_smul])] at h
  have t := congrArg f h.symm
  simp only [map_sum,map_smul,smul_eq_mul] at t
  rw [tsum_eq_sum (s:=Finset.range m) ?_]
  · refine Eq.trans ?_ (t.trans ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [cbz_apply_nonneg _ (by positivity),Int.toNat_natCast,
        VOA.Huang.AssocAssociator.gBinom_natCast,show (K:ℤ)+(d-K-r)-j=d-(r+j) by ring]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [cut,show H.smul b _ 0 = 0 from map_zero _,smul_zero,sub_zero,
        VHat.cbz_upper_neg r (j:ℤ),← mul_assoc,negOnePow_mul_self,one_mul,
        show r+(K:ℤ)-j=d-(d-K-r+j) by ring]
      rfl
  · intro j hj
    have u : m ≤ j := le_of_not_gt fun e => hj (Finset.mem_range.mpr e)
    rw [prod,bound _ (by unfold m at u;omega),show H.smul a _ 0 = 0 from map_zero _,map_zero,mul_zero]

theorem equal
    (p : ∀ s : ℝ, 0 < s → s < 1 →
      Summable fun k => prod H a b x f d k * (1+(s:ℂ))^(k-d-1))
    (q : ∀ s : ℝ, 0 < s → s < 1 →
      Summable fun r => iter H a b x f d r * (s:ℂ)^(-r-1))
    {s : ℝ} (a0 : 0 < s) (a1 : s < 1) :
    ∑' r, iter H a b x f d r * (s:ℂ)^(-r-1) =
      ∑' k, prod H a b x f d k * (1+(s:ℂ))^(k-d-1) := by
  obtain ⟨A,hA⟩ := (adjointModule H).truncation a x
  obtain ⟨B,hB⟩ := (adjointModule H).truncation b x
  obtain ⟨R,hR⟩ := (adjointModule H).truncation a b
  refine assoc_series_eq _ _ d A.toNat B R ?_ ?_
    (recurrence H a b x f d _ (fun j => hA _ (by omega)) B hB) p q a0 a1
  · intro k hk
    rw [prod,show H.smul b k x = 0 from hB k hk,show H.smul a _ 0 = 0 from map_zero _,map_zero]
  · intro r hr
    rw [iter,show H.smul a r b = 0 from hR r hr]
    rw [H.toPreVertexAlgebra.smul_zero_left,map_zero]

#print axioms equal
end MonsterRoute.AmbientSeries
