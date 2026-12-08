import LevelCycle
import FractionalBracket
import SeriesReading

/-! The zero mode is linear on the whole source after splitting by weight.
Both sides of the two Jacobi calculations below use this same operator. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier
local notation "T" => s.twist

open PowerSeries
local notation "Yt" => s.twist.YM

def modeAt (d : ℤ) : A →ₗ[ℂ] End ℂ M where
  toFun x := Yt x ((d-1)*N)
  map_add' := by intros; simp
  map_smul' := by intros; simp

open Classical in
def keep : A →ₗ[ℂ] End ℂ M :=
  (DirectSum.toModule ℂ ℤ _ (fun d => (modeAt s d).comp (V.grading d).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.grading) V.isInternal).symm.toLinearMap

theorem keep_eq {d x} (hx : x ∈ V.grading d) : keep s x = Yt x ((d-1)*N) := by
  classical
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap V.grading) V.isInternal
  let y := DirectSum.lof ℂ ℤ (fun j => ↥(V.grading j)) d ⟨x,hx⟩
  have eq : b y = x := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ℤ _ (fun j => (modeAt s j).comp (V.grading j).subtype) (b.symm x) = _
  rw [← eq,b.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof]
  rfl

def Z : A →ₗ[ℂ] Series where
  toFun u := PowerSeries.mk fun k => tr s k (keep s u)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem readZ (k : ℕ) (u : A) : coeff k (Z s u) = tr s k (keep s u) := by simp [Z]

theorem ground {p u} (hu : u ∈ V.grading p) :
    coeff 0 (Z s u) / s.size = s.groundTrace p u := by
  rw [readZ,keep_eq s hu,Nat.cast_zero]
  let f := Yt u ((p-1)*N)
  change (fun w => LinearMap.trace ℂ _ (s.twist.weightBlock f w) / s.size) (level s 0) =
    (fun w => LinearMap.trace ℂ _ (s.twist.weightBlock f w) / s.size) s.w
  rw [show level s 0 = s.w by simp [level]]

def circle (V : VertexOperatorAlgebra A) (u v : A) (l : ℤ) (c : ℂ) (K : ℕ) :=
  ∑ i ∈ range K, cbinom c i • V.smul u (l+i) v

theorem iterate {p q u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (l a b : ℤ) (ab : a+b = (p+q-l-2)*N) (K : ℕ)
    (cut : ∀ i : ℕ, K ≤ i → V.smul u (l+i) v = 0) (x : M) :
    (∑ᶠ i : ℕ, cbinom ((a:ℂ)/N) i • Yt (V.smul u (l+i) v) (a+b-i*N) x) =
      keep s (circle V u v l (a/N) K) x := by
  rw [finsum_eq_sum_of_support_subset _ (s := range K)]
  · rw [circle,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply,keep_eq s (V.smul_mem_grading hu hv _),ab]
    have e : (p+q-l-2)*(N:ℤ)-i*N = (p+q-(l+i)-1-1)*N := by ring
    rw [e]
  intro i hi
  by_contra e
  exact hi (by simp [cut i (by simpa using e)])

theorem comm {p q u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (t : ℤ)
    (coset : (idx N p t+j) % N = 0) (K : ℕ) (cut : ∀ i : ℤ, K ≤ i → V.smul u i v = 0) :
    pair s p q u v t - revPair s p q u v t =
      keep s (circle V u v 0 ((idx N p t:ℂ)/N) K) := by
  apply LinearMap.ext
  intro x
  have e := s.twist.jacobi j _ phase v x 0 _ (idx N q (-t)) coset
  rw [finsum_eq_single _ 0,iterate s hu hv _ _ _ (by unfold idx; ring) K
    (fun i hi => cut _ (by omega))] at e
  · simpa [negOnePow,cbz_zero_left,pair,revPair] using e
  · intro i hi
    rw [cbz_zero_left,ite_eq_right hi,mul_zero,zero_smul]

theorem comm_read (hn : 0 < N) {p : ℕ} (hp : 0 < p) {q u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (t : ℤ)
    (coset : (idx N p t+j) % N = 0) (K : ℕ) (cut : ∀ i : ℤ, K ≤ i → V.smul u i v = 0)
    (k : ℕ) :
    tr s k (pair s p q u v t) - tr s k (revPair s p q u v t) =
      ∑ m ∈ range K, (((t:ℂ)/N)^m / m.factorial) * coeff k (Z s (vSqZ V u p m v)) := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← map_sub,comm s hu hv phase t coset K cut,
    show (idx N p t:ℂ)/N = (p:ℂ)-1+t/N by unfold idx; push_cast; field_simp]
  simp only [circle,zero_add,bracket_expansion V u v hp _ K cut,map_sum,map_smul,smul_eq_mul,readZ]

#print axioms comm_read
#print axioms ground
end MonsterRoute.Heat
