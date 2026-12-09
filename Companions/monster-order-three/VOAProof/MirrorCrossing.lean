import ChannelJacobi
import VOA.Core.FieldCombinatorics

/-! Duality on the two real overlaps suffices for both projective
identities used in §4. This extends the subdivision author's
ChannelJacobi calculation to three unnormalized channels before
there is a vertex algebra on the acting space. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Crossing
open VOA Module Channels VOA.Classification.COne.McRaeO5b
set_option maxHeartbeats 850000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (Z : A →ₗ[ℂ] ℤ → End ℂ A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (u v : A) (x : M) (a b : ℂ)

def iter (f : M →ₗ[ℂ] ℂ) (t i : ℤ) := f (Y (Z u (-1-i) v) (t+i+1) x)

/-- The factors a,b compare the two orders to the iterate.
It suffices to test on a separating family, for example restricted duals. -/
def Duality : Prop :=
  ∃ L : Set (M →ₗ[ℂ] ℂ), Separates L ∧ ∀ f ∈ L, ∀ t,
    Matches 0 (fun i => a * outer Y 1 u v x f 0 t i)
      (fun i => b * inner Y 1 u v x f 0 t i) (iter Z Y u v x f t)

def front (l k m i : ℤ) :=
  (negOnePow i * cbz l i) •
    (a • Y u (l+k-i) (Y v (m+i) x) - negOnePow l • (b • Y v (l+m-i) (Y u (k+i) x)))

def rear (l k m i : ℤ) := cbz k i • Y (Z u (l+i) v) (k+m-i) x

theorem split_front (cut : Truncated Y) (l k m) :
    (∑ᶠ i, front Y u v x a b l k m i) =
    a • (∑ᶠ i, direct Y 1 u v x l k m i) -
      negOnePow l • (b • (∑ᶠ i, direct Y 1 v u x l m k i)) := by
  have fs {g : ℤ → M} (h : Function.HasFiniteSupport g) (c : ℂ) :
      Function.HasFiniteSupport (fun i => c • g i) :=
    Set.Finite.subset h (fun _ m e => m (by dsimp only;rw [e,smul_zero]))
  rw [smul_finsum,smul_finsum b,smul_finsum (negOnePow l),
    ← _root_.finsum_sub_distrib (fs (direct_fin Y 1 u v x (by decide) cut l k m) a)
      (fs (fs (direct_fin Y 1 v u x (by decide) cut l m k) b) _)]
  refine finsum_congr fun i => ?_
  simp only [front,direct,Nat.cast_one,mul_one]
  module

theorem rear_sum (l k m) : (∑ᶠ i, rear Z Y u v x l k m i) =
    ∑ᶠ i : ℕ, cbinom (k:ℂ) i • Y (Z u (l+i) v) (k+m-i) x := by
  symm
  apply FieldCombinatorics.finsum_nat_to_int
  · intro i h
    rw [rear,cbz_apply_neg _ h,zero_smul]
  · intro i
    rw [rear,cbz_apply_nonneg _ (by positivity),Int.toNat_natCast]
    rfl

theorem identity (zcut : ∃ r : ℤ, ∀ i, r ≤ i → Z u i v = 0) (cut : Truncated Y)
    (h : Duality Z Y u v x a b) (l k m : ℤ) :
    (∑ᶠ i, front Y u v x a b l k m i) = ∑ᶠ i, rear Z Y u v x l k m i := by
  obtain ⟨L,sep,c⟩ := h
  obtain ⟨p,hp⟩ := cut u x
  obtain ⟨q,hq⟩ := cut v x
  obtain ⟨r,hr⟩ := zcut
  let t := k+m+l
  rw [split_front _ _ _ _ _ _ cut,rear_sum]
  have fin : Function.HasFiniteSupport
      (fun i : ℕ => cbinom (k:ℂ) i • Y (Z u (l+i) v) (k+m-i) x) := by
    apply (Set.finite_Iic (r-l).toNat).subset
    intro i hi
    by_contra e
    change ¬ i ≤ _ at e
    exact hi (by simp [hr (l+i) (by omega)])
  apply sep
  intro f hf
  have d := (c f hf t).translate_by k
  rw [zero_add] at d
  have upper : ∀ n : ℤ, q+k-t < n → a * outer Y 1 u v x f 0 t (n-k) = 0 := by
    intro n hn
    simp only [outer,Nat.cast_one,mul_one]
    rw [hq _ (by omega),map_zero,map_zero,mul_zero]
  have lower : ∀ n : ℤ, n < k-p → b * inner Y 1 u v x f 0 t (n-k) = 0 := by
    intro n hn
    simp only [Channels.inner,Nat.cast_one,mul_one]
    rw [hp _ (by omega),map_zero,map_zero,mul_zero]
  have bound : ∀ n : ℤ, n < -r → iter Z Y u v x f t n = 0 := by
    intro n hn
    simp [iter,hr _ (by omega : r ≤ -1-n)]
  have e := residue upper lower bound d l
  rw [map_sub,map_smul,map_smul,map_smul,map_finsum f (direct_fin Y 1 u v x (by decide) cut l k m),
    map_finsum f (direct_fin Y 1 v u x (by decide) cut l m k),map_finsum f fin]
  simp only [smul_eq_mul,mul_finsum]
  unfold resInf resZero shift at e
  refine Eq.trans ?_ (e.trans ?_)
  · congr 1
    · refine finsum_congr fun i => ?_
      simp only [direct,map_smul,smul_eq_mul,Channels.outer]
      unfold t
      ring_nf
    · rw [mul_finsum]
      refine finsum_congr fun i => ?_
      simp only [direct,map_smul,smul_eq_mul,Channels.inner]
      unfold t
      ring_nf
  · refine finsum_congr fun i => ?_
    rw [map_smul,smul_eq_mul,iter]
    unfold t
    ring_nf

#print axioms identity
end MonsterRoute.Reflection.Single.Crossing
end
