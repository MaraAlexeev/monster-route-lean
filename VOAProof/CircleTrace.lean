import ModeTrace
import ShiftSides
import VOA.Modules.Translation

/-! The minus-two Jacobi identity at one level. Only the first k
terms on either side can contribute to the coefficient of order k. -/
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

open Offset
local notation "Yt" => s.twist.YM

theorem sign_two (i : ℕ) : negOnePow i * cbz (-2) i = (i:ℂ)+1 := by
  rw [cbz_apply_nonneg _ (by omega),Int.toNat_natCast,gBinom_neg_two,
    negOnePow_eq_zpow,zpow_natCast,← mul_assoc,← mul_pow]
  norm_num [add_comm]

theorem residue (r : Fin N) {j : ℕ} (h : ((r.val:ℤ)+j)%N = 0) (a : ℤ) :
    (a*N+r.val+j)%N = 0 := by
  rw [add_assoc,Int.add_emod,Int.mul_emod_left,h]
  simp

theorem too_far (per : g^N = 1) (hn : 0 < N) {p u} (hu : u ∈ V.grading p)
    {k t : ℤ} (lt : k < t) {x : M} (hx : x ∈ piece s k) :
    Yt u (idx N p t) x = 0 := by
  have e := lands s hn per hu (t := t) rfl x hx
  rwa [negative s hn (sub_neg.mpr lt),Submodule.mem_bot] at e

theorem circle_trace (per : g^N = 1) {p q u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (hr : ((r.val:ℤ)+j)%N = 0)
    (K : ℕ) (cut : ∀ i : ℕ, K ≤ i → V.smul u (-2+i) v = 0) (k : ℕ) :
    PowerSeries.coeff k (Z s (circle V u v (-2) (((p*N+r.val:ℤ):ℂ)/N) K)) =
      ∑ i ∈ range k, ((i:ℂ)+1) *
        (tr s k (pair s p q u v (-((left r).d i:ℤ))) -
          tr s k (revPair s p q u v ((right r).d i))) := by
  let a := p*(N:ℤ)+r.val
  let b := q*(N:ℤ)-r.val
  let F (i : ℤ) (x : M) := (negOnePow i * cbz (-2) i) •
      (Yt u (-2*N+a-i*N) (Yt v (b+i*N) x) -
       negOnePow (-2) • Yt v (-2*N+b-i*N) (Yt u (a+i*N) x))
  let H (i : ℕ) := ((i:ℂ)+1) •
    (pair s p q u v (-((left r).d i:ℤ)) - revPair s p q u v ((right r).d i))
  have term (i : ℕ) (x : M) : F i x = H i x := by
    simp only [F,H,pair,revPair,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      sign_two,show negOnePow (-2) = 1 by rw [negOnePow_eq_zpow]; norm_num,
      one_smul,left_d,right_d,idx,a,b]
    ring_nf
  have e : tr s k (keep s (circle V u v (-2) ((a:ℂ)/N) K)) = tr s k (∑ i ∈ range k, H i) := by
    apply tr_eq
    intro x hx
    have h := s.twist.jacobi j _ phase v x (-2) a b (residue r hr p)
    rw [iterate s hu hv _ _ _ (by unfold a b; ring) K cut] at h
    change (∑ᶠ i : ℤ, F i x) = _ at h
    rw [← h,finsum_eq_sum_of_support_subset _ (s := (range k).image (fun i : ℕ => (i:ℤ)))]
    · rw [Finset.sum_image (by exact Int.ofNat_injective.injOn),LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => term i x)
    intro i hi
    change F i x ≠ 0 at hi
    by_cases neg : i < 0
    · exact (hi (by unfold F; rw [cbz_apply_neg _ neg,mul_zero,zero_smul])).elim
    lift i to ℕ using le_of_not_gt neg
    refine mem_image.mpr ⟨i,?_,rfl⟩
    by_contra bad
    have big := le_of_not_gt (mt mem_range.mpr bad)
    have l := (left r).large i
    have d := (right r).large i
    apply hi
    rw [term]
    simp only [H,pair,revPair,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,neg_neg]
    rw [too_far s per r.pos hv (by omega) hx,too_far s per r.pos hu (by omega) hx]
    simp
  rw [readZ,e,map_sum]
  simp only [H,map_smul,map_sub,smul_eq_mul]

#print axioms circle_trace
end MonsterRoute.Heat
