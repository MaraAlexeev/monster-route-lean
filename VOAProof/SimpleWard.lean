import Ward
import NumericalExistence

/-! The simple pole identity in a nontrivial phase. The smaller
positive delay is available because the offset is nonzero. -/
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

def near (r : Fin N) (live : 0 < r.val) : Side N where
  b := shift r
  pos := by unfold shift; exact div_pos (by exact_mod_cast live) (by exact_mod_cast r.pos)
  d i := N*i+r.val
  large i := by have := Nat.le_mul_of_pos_left i r.pos; omega
  law i := by
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
    unfold shift
    push_cast
    field_simp

theorem near_d (r : Fin N) (live : 0 < r.val) (i : ℕ) :
    ((near r live).d i:ℤ) = N*(i:ℤ)+r.val := by simp [near]

theorem sign_one (i : ℕ) : negOnePow i * cbz (-1) i = 1 := by
  rw [cbz_apply_nonneg _ (by omega),Int.toNat_natCast,gBinom_neg_one,
    negOnePow_eq_zpow,zpow_natCast,← mul_pow]
  norm_num

theorem simple_trace (per : g^N = 1) {p q u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (live : 0 < r.val) (hr : ((r.val:ℤ)+j)%N = 0)
    (K : ℕ) (cut : ∀ i : ℕ, K ≤ i → V.smul u (-1+i) v = 0) (k : ℕ) :
    PowerSeries.coeff k (Z s (circle V u v (-1) ((((p-1)*N+r.val:ℤ):ℂ)/N) K)) =
      ∑ i ∈ range k, (tr s k (pair s p q u v (-((left r).d i:ℤ))) +
          tr s k (revPair s p q u v ((near r live).d i))) := by
  let a := (p-1)*(N:ℤ)+r.val
  let b := q*(N:ℤ)-r.val
  let F (i : ℤ) (x : M) := (negOnePow i * cbz (-1) i) •
      (Yt u (-1*N+a-i*N) (Yt v (b+i*N) x) -
       negOnePow (-1) • Yt v (-1*N+b-i*N) (Yt u (a+i*N) x))
  let H (i : ℕ) := (pair s p q u v (-((left r).d i:ℤ)) + revPair s p q u v ((near r live).d i))
  have term (i : ℕ) (x : M) : F i x = H i x := by
    simp only [F,H,pair,revPair,LinearMap.add_apply,LinearMap.comp_apply,
      sign_one,show negOnePow (-1) = -1 by rw [negOnePow_eq_zpow]; norm_num,
      neg_one_smul,sub_neg_eq_add,one_smul,left_d,near_d,idx,a,b]
    ring_nf
  have e : tr s k (keep s (circle V u v (-1) ((a:ℂ)/N) K)) = tr s k (∑ i ∈ range k, H i) := by
    apply tr_eq
    intro x hx
    have h := s.twist.jacobi j _ phase v x (-1) a b (residue r hr (p-1))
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
    have d := (near r live).large i
    apply hi
    rw [term]
    simp only [H,pair,revPair,LinearMap.add_apply,LinearMap.comp_apply,neg_neg]
    rw [too_far s per r.pos hv (by omega) hx,too_far s per r.pos hu (by omega) hx]
    simp
  rw [readZ,e,map_sum]
  simp only [H,map_add]

#print axioms simple_trace
end MonsterRoute.Heat
end

/-! The Ward equation for a simple pole in a nonzero phase. -/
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
variable (per : g^N = 1) {p : ℕ} (hp : 0 < p) {q : ℤ} {u v : A}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j : ℕ} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (hr : ((r.val:ℤ)+j)%N = 0)
    (K : ℕ) (cut : ∀ i : ℤ, K ≤ i → V.smul u i v = 0)

def plain (t : Side N) (ε : ℂ) (m i : ℕ) :=
  (ε*((i:ℂ)+(t.b:ℂ)))^m / m.factorial

include per hp hu hv phase hr cut


theorem simple_left (k : ℕ) :
    PowerSeries.coeff k (∑ m ∈ range K,
      repeats (left r).d (plain (left r) (-1) m) * Z s (vSqZ V u p m v)) =
    ∑ i ∈ range k, -tr s k (pair s p q u v (-((left r).d i:ℤ))) := by
  refine recover (left r).large K _ _ (fun i z =>
    -tr s z (pair s p q u v (-((left r).d i:ℤ)))) ?_ ?_ k
  · intro i z lt
    rw [trace_pair s r.pos per hu hv,tr_negative s r.pos (by omega),neg_zero]
  intro i n
  let d := (left r).d i
  have coset : (idx N p (-(d:ℤ))+j)%N = 0 := by
    rw [show idx N p (-(d:ℤ)) = ((p:ℤ)-1-(i+1))*N+r.val by
      unfold d idx; rw [left_d]; ring]
    exact residue r hr _
  have h := comm_read s r.pos hp hu hv phase _ coset K cut n
  have cy := trace_pair s r.pos per hu hv ((n:ℤ)+d) (-(d:ℤ))
  rw [show (n:ℤ)+d+ -(d:ℤ) = n by ring] at cy
  rw [cy,neg_sub_neg,h]
  apply Finset.sum_congr rfl
  intro m _
  unfold d plain
  rw [Int.cast_neg,neg_div,distance r.pos,neg_one_mul]

theorem simple_right (live : 0 < r.val) (k : ℕ) :
    PowerSeries.coeff k (∑ m ∈ range K,
      repeats (near r live).d (plain (near r live) 1 m) * Z s (vSqZ V u p m v)) =
    ∑ i ∈ range k, tr s k (revPair s p q u v ((near r live).d i)) := by
  refine recover (near r live).large K _ _ (fun i z =>
    tr s z (revPair s p q u v ((near r live).d i))) ?_ ?_ k
  · intro i z lt
    have h := trace_pair s r.pos per hu hv (z-((near r live).d i:ℤ)) ((near r live).d i)
    rw [sub_add_cancel,tr_negative s r.pos (by omega)] at h
    rw [← h]
  intro i n
  let d := (near r live).d i
  have coset : (idx N p d+j)%N = 0 := by
    rw [show idx N p d = ((p:ℤ)-1+i)*N+r.val by
      unfold d idx; rw [near_d]; ring]
    exact residue r hr _
  have h := comm_read s r.pos hp hu hv phase _ coset K cut n
  rw [← trace_pair s r.pos per hu hv,h]
  apply Finset.sum_congr rfl
  intro m _
  unfold d plain
  rw [distance r.pos,one_mul]

theorem simple_ward (live : 0 < r.val) (B : ℕ)
    (tail : ∀ i : ℕ, B ≤ i → V.smul u (-1+i) v = 0) :
    Z s (circle V u v (-1) (((((p:ℤ)-1)*N+r.val:ℤ):ℂ)/N) B) +
      ∑ m ∈ range K, (repeats (left r).d (plain (left r) (-1) m) -
        repeats (near r live).d (plain (near r live) 1 m)) * Z s (vSqZ V u p m v) = 0 := by
  ext k
  simp_rw [sub_mul (repeats _ _) (repeats _ _),Finset.sum_sub_distrib]
  rw [map_add,simple_trace s per hu hv phase r live hr B tail,map_sub,
    simple_left s per hp hu hv phase r hr K cut,simple_right s per hp hu hv phase r hr K cut live,
    map_zero,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  ring

#print axioms simple_ward
end MonsterRoute.Heat
end

/-! Both pole identities hold in a single scalar solution. Clearing
the vacuum series lets us transfer the second identity without any
convergence assumption on twisted one-point functions. -/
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

open Offset PowerSeries

def plainValue (t : Side N) (ε : ℂ) (m : ℕ) (x : ℝ) : ℂ :=
  ε^m / m.factorial * (lambert t.b m x : ℂ)

theorem plain_reads (t : Side N) (pn : 0 < N) (ε : ℂ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    reads (nome N x) (repeats t.d (plain t ε m)) (plainValue t ε m x) := by
  have h := term_sum t.pos hx m
  have a := h.hasSum
  rw [h.tsum_prod] at a
  apply repeats_reads t.large
  refine ((Complex.ofRealCLM.hasSum a).mul_left (ε^m / m.factorial)).congr_fun ?_
  rintro ⟨n,l⟩
  simp only [plain,t.geometric pn,Complex.ofRealCLM_apply,Function.uncurry_apply_pair,term]
  push_cast
  rw [mul_pow]
  ring

def plainDisk (t : Side N) (pn : 0 < N) (ε : ℂ) (m : ℕ) : disk N :=
  ⟨repeats t.d (plain t ε m),fun _ hx => ⟨_,plain_reads t pn ε m hx⟩⟩

def simpleCoeff (r : Fin N) (live : 0 < r.val) (m : ℕ) : disk N :=
  plainDisk (left r) r.pos (-1) m - plainDisk (near r live) r.pos 1 m

theorem eval_simple (r : Fin N) (live : 0 < r.val) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    evaluate N hx (simpleCoeff r live m) =
      plainValue (left r) (-1) m x - plainValue (near r live) 1 m x := by
  have t (b : Side N) (c : ℂ) :
      evaluate N hx (plainDisk b r.pos c m) = plainValue b c m x :=
    HasSum.unique (at_reads hx _) (plain_reads b r.pos c m hx)
  rw [simpleCoeff,map_sub,t,t]

theorem pass_relation (per : g^N = 1) {H : A →ₗ[ℂ] disk N}
    (control : ∀ u, controls g (H V.vacuum) u (H u)) (w : A) (v : ℕ → A)
    (c : ℕ → disk N) (K : ℕ)
    (h : Z s w + ∑ m ∈ range K, (c m).val * Z s (v m) = 0) :
    H w + ∑ m ∈ range K, c m * H (v m) = 0 := by
  have nz : Z s V.vacuum ≠ 0 := fun e => vacuum_unit s (by rw [e,map_zero])
  have eq (u) : (disk N).val (H u) * Z s V.vacuum = (disk N).val (H V.vacuum) * Z s u :=
    (control u _ _ _ (formal_ward s per)).symm
  apply Subtype.ext
  apply mul_right_cancel₀ nz
  change (disk N).val (H w + ∑ m ∈ range K, c m * H (v m)) * Z s V.vacuum = (disk N).val 0 * Z s V.vacuum
  rw [map_add,map_sum,map_zero,zero_mul,add_mul,sum_mul]
  simp only [map_mul,mul_assoc,eq]
  simp_rw [mul_left_comm _ ((disk N).val (H V.vacuum)) (Z s _),← mul_sum,← mul_add]
  exact (congrArg (fun z => (disk N).val (H V.vacuum) * z) h).trans (mul_zero _)

theorem both_poles (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V)
    (hol : Holomorphic V) (s : Sample g N) :
    ∃ H : A →ₗ[ℂ] disk N, H V.vacuum ≠ 0 ∧ wardAt g N (AlgHom.id ℂ (disk N)) H ∧
      ∀ (D p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
      ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
      ∀ r : Fin N, ((r.val:ℤ)+j)%N = 0 → ∀ live : 0 < r.val,
        H (circle V u v (-1) (((((p:ℤ)-1)*N+r.val:ℤ):ℂ)/N) (D+2)) +
          ∑ m ∈ range (width D), simpleCoeff r live m * H (sqMode V m u v) = 0 := by
  obtain ⟨H,nz,sol,control⟩ := scalar_solution pos per sr hol s
  refine ⟨H,nz,sol,?_⟩
  intro D p q hp _ le u hu v hv j phase r hr live
  apply pass_relation s per control
  simp only [sqMode_of_mem_grading V hu,Int.toNat_natCast]
  exact simple_ward s per hp hu hv phase r hr _ (cut_at V hu hv (by unfold width; omega))
    live _ (fun i hi => cut_at V hu hv (K := D) (by omega) _ (by omega))

#print axioms eval_simple
#print axioms both_poles
end MonsterRoute.Heat
end
