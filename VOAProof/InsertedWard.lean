import TraceDelay
import CircleTrace
import SideSeries

/-! Repeated delays with an automorphism inserted in the trace.
Each pass around the trace contributes a scalar phase. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
set_option maxHeartbeats 850000

def repeats (d : ℕ → ℕ) (z : ℂ) (a : ℕ → ℂ) : Series := PowerSeries.mk fun k =>
  ∑ p ∈ box k, if delay d p = k then (z^(p.2+1) * a p.1) else 0

theorem repeats_reads {d : ℕ → ℕ} (hd : ∀ i, i < d i) (z : ℂ) (a : ℕ → ℂ) (q total : ℂ)
    (h : HasSum (fun p : ℕ × ℕ => (z^(p.2+1) * a p.1) * q ^ delay d p) total) : reads q (repeats d z a) total := by
  classical
  refine (h.tsum_fiberwise (delay d)).congr_fun (fun k => ?_)
  rw [repeats,coeff_mk,Finset.sum_mul]
  rw [_root_.tsum_subtype _ (fun p => (z^(p.2+1) * a p.1) * q ^ delay d p)]
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,ite_mul,zero_mul]
  rw [tsum_eq_sum (s := box k) (fun p hp => ite_eq_right (fun e => hp (in_box hd (le_of_eq e))))]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rename_i e
    rw [e]
  · rfl

theorem coeff_box {d : ℕ → ℕ} (hd : ∀ i, i < d i) (z : ℂ) (a : ℕ → ℂ) {m k : ℕ} (le : m ≤ k) :
    coeff m (repeats d z a) = ∑ p ∈ box k, if delay d p = m then (z^(p.2+1) * a p.1) else 0 := by
  rw [repeats,coeff_mk]
  refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp => ite_eq_right fun e => hp (in_box hd e.le))
  simp only [box,mem_product,mem_range] at hp ⊢
  omega

theorem coeff_convolution {d : ℕ → ℕ} (hd : ∀ i, i < d i) (z : ℂ) (a : ℕ → ℂ) (w : Series) (k : ℕ) :
    coeff k (repeats d z a * w) =
      ∑ p ∈ box k, if delay d p ≤ k then (z^(p.2+1) * a p.1) * coeff (k-delay d p) w else 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (repeats d z a) * coeff j w)]
  have eq (i) (hi : i ∈ range (k+1)) :
      coeff i (repeats d z a) * coeff (k-i) w =
      ∑ p ∈ box k, if delay d p = i then (z^(p.2+1) * a p.1) * coeff (k-i) w else 0 := by
    rw [coeff_box hd z a (show i ≤ k by simpa using hi),Finset.sum_mul]
    simp only [ite_mul,zero_mul]
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp

#print axioms repeats_reads
#print axioms coeff_convolution
end MonsterRoute.Heat.Twining
end

/-! Weighted telescoping of a cyclic trace. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
set_option maxHeartbeats 850000

theorem rewind {d : ℕ} (hd : 0 < d) (z : ℂ) (f : ℤ → ℂ) (zero : ∀ i < (d:ℤ), f i = 0) (k : ℕ) :
    (∑ l ∈ range k, if d*(l+1) ≤ k then
      z^l * (f ((↑(k-d*(l+1) : ℕ) : ℤ)+d) - z*f (↑(k-d*(l+1) : ℕ) : ℤ)) else 0) = f k := by
  let h := fun l : ℕ => z^l * f ((k:ℤ) - d*l)
  have step (l : ℕ) :
      (if d*(l+1) ≤ k then
        z^l * (f ((↑(k-d*(l+1) : ℕ) : ℤ)+d) - z*f (↑(k-d*(l+1) : ℕ) : ℤ)) else 0) =
        h l - h (l+1) := by
    unfold h
    split
    · rename_i e
      rw [Nat.cast_sub e]
      push_cast
      rw [show (k:ℤ)-d*((l:ℤ)+1)+d = k-d*l by ring,pow_succ]
      ring
    · rename_i e
      have t : (k:ℤ) < d*((l:ℤ)+1) := by exact_mod_cast lt_of_not_ge e
      rw [zero _ (show (k:ℤ)-d*l < d by
            rw [mul_add,mul_one] at t
            omega),zero _ (by push_cast; omega)]
      ring
  simp_rw [step]
  rw [Finset.sum_range_sub',show h k = 0 from ?_,sub_zero]
  · simp [h]
  · apply mul_eq_zero_of_right
    apply zero
    have le : (k:ℤ) ≤ d*k := by exact_mod_cast Nat.le_mul_of_pos_left k hd
    omega

/-- A common finite list of series gives all the differences. Sum them
with their repeated delays to recover the first trace on each progression. -/
theorem recover {d : ℕ → ℕ} (hd : ∀ i, i < d i) (z : ℂ) (K : ℕ)
    (a : ℕ → ℕ → ℂ) (w : ℕ → Series) (f : ℕ → ℤ → ℂ)
    (zero : ∀ i z, z < (d i:ℤ) → f i z = 0)
    (diff : ∀ i k, f i ((k:ℕ) + (d i:ℤ)) - z*f i k = z *
      ∑ m ∈ range K, a m i * coeff k (w m)) (k : ℕ) :
    coeff k (∑ m ∈ range K, repeats d z (a m) * w m) =
      ∑ i ∈ range k, f i k := by
  rw [map_sum]
  simp_rw [coeff_convolution hd,box,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm,← rewind (d := d i) (by have := hd i; omega) z (f i) (zero i)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases e : delay d (i,l) ≤ k
  · simp only [ite_eq_left e,ite_eq_left (show d i*(l+1) ≤ k from e)]
    rw [diff,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [delay,pow_succ]
    ring
  · simp only [ite_eq_right e,ite_eq_right (show ¬ d i*(l+1) ≤ k from e),sum_const_zero]

#print axioms recover
end MonsterRoute.Heat.Twining
end

/-! Move a mode through a trace with a grading-preserving insertion.
Only its commutation with the first field is needed. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier
local notation "Yt" => s.twist.YM

structure Insertion (s : Sample g N) where
  op : End ℂ s.carrier
  graded : ∀ k x, x ∈ piece s k → op x ∈ piece s k

variable (H : Insertion s)
def read (k : ℤ) : End ℂ M →ₗ[ℂ] ℂ where
  toFun f := tr s k (H.op.comp f)
  map_add' := by intros; rw [LinearMap.comp_add,map_add]
  map_smul' := by
    intro c f
    have e : H.op.comp (c • f) = c • H.op.comp f := LinearMap.ext (fun x => map_smul H.op c (f x))
    rw [e,map_smul]; rfl

theorem agree {k} {f h : End ℂ M} (eq : ∀ x ∈ piece s k, f x = h x) :
    read s H k f = read s H k h :=
  tr_eq s (fun x hx => congrArg H.op (eq x hx))

theorem below (pos : 0 < N) {k : ℤ} (hk : k < 0) (f : End ℂ M) :
    read s H k f = 0 := tr_negative s pos hk _

def phaseOn (u : A) (a : ℂ) : Prop :=
  ∀ i x, H.op (Yt u i x) = a • Yt u i (H.op x)

theorem rotate (pos : 0 < N) (per : g^N = 1) {p q u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) {a} (ph : phaseOn s H u a) (k t : ℤ) :
    read s H k (pair s p q u v t) = a * read s H (k+t) (revPair s p q u v t) := by
  let B := Yt v (idx N q (-t))
  let C := Yt u (idx N p t)
  have e : H.op.comp (C.comp B) = a • C.comp (H.op.comp B) :=
    LinearMap.ext (fun x => ph _ (B x))
  change tr s k (H.op.comp (C.comp B)) = a * tr s (k+t) ((H.op.comp B).comp C)
  rw [e,map_smul,smul_eq_mul]
  exact congrArg (fun z => a*z) (cycle s C (H.op.comp B)
    (lands s pos per hu (by omega)) (fun x hx => H.graded _ _ (lands s pos per hv (by omega) x hx)))

def series : A →ₗ[ℂ] Series where
  toFun u := PowerSeries.mk fun k => read s H k (keep s u)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem coeff_series (k : ℕ) (u : A) :
    coeff k (series s H u) = read s H k (keep s u) := by simp [series]

open Offset

theorem inserted_comm (hn : 0 < N) {p : ℕ} (hp : 0 < p) {q u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (t : ℤ)
    (coset : (idx N p t+j) % N = 0) (K : ℕ) (cut : ∀ i : ℤ, K ≤ i → V.smul u i v = 0)
    (k : ℕ) :
    read s H k (pair s p q u v t) - read s H k (revPair s p q u v t) =
      ∑ m ∈ range K, (((t:ℂ)/N)^m / m.factorial) * coeff k (series s H (vSqZ V u p m v)) := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← map_sub,comm s hu hv phase t coset K cut,
    show (idx N p t:ℂ)/N = (p:ℂ)-1+t/N by unfold idx; push_cast; field_simp]
  simp only [circle,zero_add,bracket_expansion V u v hp _ K cut,map_sum,map_smul,smul_eq_mul,coeff_series]

theorem inserted_circle (per : g^N = 1) {p q u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (hr : ((r.val:ℤ)+j)%N = 0)
    (K : ℕ) (cut : ∀ i : ℕ, K ≤ i → V.smul u (-2+i) v = 0) (k : ℕ) :
    PowerSeries.coeff k (series s H (circle V u v (-2) (((p*N+r.val:ℤ):ℂ)/N) K)) =
      ∑ i ∈ range k, ((i:ℂ)+1) *
        (read s H k (pair s p q u v (-((left r).d i:ℤ))) -
          read s H k (revPair s p q u v ((right r).d i))) := by
  let a := p*(N:ℤ)+r.val
  let b := q*(N:ℤ)-r.val
  let F (i : ℤ) (x : M) := (negOnePow i * cbz (-2) i) •
      (Yt u (-2*N+a-i*N) (Yt v (b+i*N) x) -
       negOnePow (-2) • Yt v (-2*N+b-i*N) (Yt u (a+i*N) x))
  let terms (i : ℕ) := ((i:ℂ)+1) •
    (pair s p q u v (-((left r).d i:ℤ)) - revPair s p q u v ((right r).d i))
  have term (i : ℕ) (x : M) : F i x = terms i x := by
    simp only [F,terms,pair,revPair,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      sign_two,show negOnePow (-2) = 1 by rw [negOnePow_eq_zpow]; norm_num,
      one_smul,left_d,right_d,idx,a,b]
    ring_nf
  have e : read s H k (keep s (circle V u v (-2) ((a:ℂ)/N) K)) = read s H k (∑ i ∈ range k, terms i) := by
    apply agree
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
    simp only [terms,pair,revPair,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,neg_neg]
    rw [too_far s per r.pos hv (by omega) hx,too_far s per r.pos hu (by omega) hx]
    simp
  rw [coeff_series,e,map_sum]
  simp only [terms,map_smul,map_sub,smul_eq_mul]

#print axioms rotate
#print axioms inserted_circle
end MonsterRoute.Heat.Twining
end

/-! Ward identity for a commuting insertion. Each winding around
the trace contributes the phase or its inverse. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier
local notation "T" => s.twist

open Offset
variable (H : Insertion s) {a : ℂ} (nz : a ≠ 0)
variable (per : g^N = 1) {p : ℕ} (hp : 0 < p) {q : ℤ} {u v : A}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j : ℕ} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (hr : ((r.val:ℤ)+j)%N = 0)
    (ins : phaseOn s H u a) (K : ℕ) (cut : ∀ i : ℤ, K ≤ i → V.smul u i v = 0)

include per hp hu hv phase hr ins cut


theorem negative_side (k : ℕ) :
    PowerSeries.coeff k (∑ m ∈ range K,
      repeats (left r).d a (weight (left r) (-1) m) * series s H (vSqZ V u p m v)) =
    ∑ i ∈ range k, -((i:ℂ)+1) * read s H k (pair s p q u v (-((left r).d i:ℤ))) := by
  refine recover (left r).large a K _ _ (fun i z =>
    -((i:ℂ)+1) * read s H z (pair s p q u v (-((left r).d i:ℤ)))) ?_ ?_ k
  · intro i z lt
    rw [rotate s H r.pos per hu hv ins,below s H r.pos (by omega),mul_zero,mul_zero]
  intro i n
  let d := (left r).d i
  have coset : (idx N p (-(d:ℤ))+j)%N = 0 := by
    rw [show idx N p (-(d:ℤ)) = ((p:ℤ)-1-(i+1))*N+r.val by
      unfold d idx; rw [left_d]; ring]
    exact residue r hr _
  have h := inserted_comm s H r.pos hp hu hv phase _ coset K cut n
  have cy := rotate s H r.pos per hu hv ins ((n:ℤ)+d) (-(d:ℤ))
  rw [show (n:ℤ)+d+ -(d:ℤ) = n by ring] at cy
  rw [cy,show ∀ a b c t : ℂ, -t*(a*b)-a*(-t*c) = a*(t*(c-b)) by intros; ring,h]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold d weight
  rw [Int.cast_neg,neg_div,distance r.pos,neg_one_mul,mul_assoc]

include nz
theorem positive_side (k : ℕ) :
    PowerSeries.coeff k (∑ m ∈ range K,
      repeats (right r).d a⁻¹ (weight (right r) 1 m) * series s H (vSqZ V u p m v)) =
    ∑ i ∈ range k, ((i:ℂ)+1) * read s H k (revPair s p q u v ((right r).d i)) := by
  refine recover (right r).large a⁻¹ K _ _ (fun i z =>
    ((i:ℂ)+1) * read s H z (revPair s p q u v ((right r).d i))) ?_ ?_ k
  · intro i z lt
    have h := rotate s H r.pos per hu hv ins (z-((right r).d i:ℤ)) ((right r).d i)
    rw [sub_add_cancel,below s H r.pos (by omega)] at h
    rw [zero_eq_mul] at h
    rw [h.resolve_left nz,mul_zero]
  intro i n
  let d := (right r).d i
  have coset : (idx N p d+j)%N = 0 := by
    rw [show idx N p d = ((p:ℤ)-1+(i+1))*N+r.val by
      unfold d idx; rw [right_d]; ring]
    exact residue r hr _
  have h := inserted_comm s H r.pos hp hu hv phase _ coset K cut n
  have cy := rotate s H r.pos per hu hv ins n (d:ℤ)
  rw [← inv_mul_eq_iff_eq_mul₀ nz] at cy
  rw [← cy,show ∀ t a x y : ℂ, t*(a*x)-a*(t*y) = a*(t*(x-y)) by intros; ring,h]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold d weight
  rw [distance r.pos,one_mul,mul_assoc]

theorem ward (B : ℕ) (tail : ∀ i : ℕ, B ≤ i → V.smul u (-2+i) v = 0) :
    series s H (circle V u v (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) B) +
      ∑ m ∈ range K, (repeats (left r).d a (weight (left r) (-1) m) +
        repeats (right r).d a⁻¹ (weight (right r) 1 m)) * series s H (vSqZ V u p m v) = 0 := by
  ext k
  simp_rw [add_mul,Finset.sum_add_distrib]
  rw [map_add,inserted_circle s H per hu hv phase r hr B tail,map_add,
    negative_side s H per hp hu hv phase r hr ins K cut,positive_side s H nz per hp hu hv phase r hr ins K cut,
    map_zero,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  ring

#print axioms ward
end MonsterRoute.Heat.Twining
end
