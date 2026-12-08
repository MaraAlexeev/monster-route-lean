import PoleWeight
import Mathlib.RingTheory.PowerSeries.Expand
import CuspGeometry

/-! Compare two power series whose natural denominators need not
divide each other. A common multiple lets each keep its own origin. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

variable {M : ℕ}

theorem expand_read (pn : 0 < N) (pm : 0 < M) {x : ℝ} (hx : 0 < x) (d : disk N) :
    reads (nome (N*M) x) (expand M pm.ne' d.val) (evaluate N hx d) := by
  have e : expand M pm.ne' d.val = thin M (fun i => coeff i d.val) := by
    ext n
    rw [coeff_expand,thin,coeff_mk]
  rw [e]
  apply thin_sum pm (mul_pos pn pm)
  have q : nome 1 (((M:ℝ)/(N*M:ℕ))*x) = nome N x := by
    rw [nome,nome,Nat.cast_one,div_one]
    congr 2
    push_cast
    have p : (M:ℝ) ≠ 0 := by exact_mod_cast pm.ne'
    field_simp
  rw [q]
  exact at_reads hx d

def widen (pn : 0 < N) (pm : 0 < M) (d : disk N) : disk (N*M) :=
  ⟨expand M pm.ne' d.val,fun _ hx => ⟨_,expand_read pn pm hx d⟩⟩

theorem expand_levels (pn : 0 < N) (pm : 0 < M) (s : Sample g N) (n : ℕ) :
    spectrumThrough (N*M) s.w n (expand M pm.ne' (Z s V.vacuum))
      (expand M pm.ne' (Z s V.conformalVector)) := by
  intro i _
  by_cases h : M ∣ i
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul,coeff_expand_mul,conformal_level]
    push_cast
    have p : (M:ℂ) ≠ 0 := by exact_mod_cast pm.ne'
    have q : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    field_simp
  simp [coeff_expand,h]

theorem common_grid (s : Sample g N) (pn : 0 < N) (pm : 0 < M) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {f : disk 1} {t : ℝ}
    (law : expansion (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pn,per⟩)) f t (1/M)) :
    ∀ n, coeff n (expand N pn.ne' f.val) =
      (coeff 0 f.val / coeff 0 (Z s V.vacuum)) * coeff n (expand M pm.ne' (Z s V.vacuum)) := by
  have h := expansion_weight s pn per sr hol charge law
  have r : (1:ℝ)/M = (N:ℝ)/(N*M:ℕ) := by
    push_cast
    have p : (N:ℝ) ≠ 0 := by exact_mod_cast pn.ne'
    field_simp
  rw [r] at law
  obtain ⟨v,z,eq,_,levels,_,rep⟩ := stretched_at (mul_pos pn pm) pn law
  obtain ⟨d,c,ne,e,k⟩ := transfer_on s pn per sr hol charge (mul_pos pn pm) (widen pn pm)
    (fun hx b => HasSum.unique (at_reads hx _) (expand_read pn pm hx b)) rep
  have ve : v.val = expand N pn.ne' f.val := by
    rw [eq]
    ext i
    rw [coeff_expand,thin,coeff_mk]
  have nz : expand M pm.ne' d.val ≠ 0 := by
    intro no
    apply ne
    ext i
    have a := congrArg (PowerSeries.coeff (R := ℂ) (M*i)) no
    simpa using a
  have cross := congrArg (expand M pm.ne') e
  rw [map_mul,map_mul] at cross
  have unit : constantCoeff (expand M pm.ne' (Z s V.vacuum)) ≠ 0 := by
    rw [constantCoeff_expand]
    exact vacuum_unit s
  intro n
  have a := recover_level (mul_pos pn pm) nz unit cross (expand_levels pn pm s n)
    (w := v.val) (u := z.val) (fun i _ => by rw [h]; exact levels i)
    (by
      change (widen pn pm d).val * z.val - (widen pn pm c).val * v.val ∈ _
      rw [k,sub_self]
      exact Submodule.zero_mem _)
  simpa only [ve,coeff_zero_eq_constantCoeff_apply,constantCoeff_expand] using a

theorem cusp_grid (s : Sample g N) (pn : 0 < N) (pm : 0 < M) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {f : disk 1} {t : ℝ}
    (law : expansion (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pn,per⟩)) f t (1/M))
    (i : ℕ) (ne : coeff i f.val ≠ 0) : M ∣ N*i := by
  have e := common_grid s pn pm per sr hol charge law (N*i)
  rw [coeff_expand_mul] at e
  by_contra no
  rw [coeff_expand_of_not_dvd _ _ _ no,mul_zero] at e
  exact ne e

#print axioms common_grid
#print axioms cusp_grid
end MonsterRoute.Heat.Twining
end

/-! Control growth at zero for powers of the chosen symmetry.
The supplied denominator N can be a multiple of the true order. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

theorem pole_bound (s : Sample g N) (pn : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {m : ℕ} (hm : 0 < m) (grid : s.w = (m:ℂ)/N)
    {f : disk 1} {r : ℝ}
    (law : expansion (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pn,per⟩)) f r r) :
    r * (orderOf g:ℝ) ≤ 1 := by
  have e := expansion_weight s pn per sr hol charge law
  obtain ⟨b,hb,rfl⟩ := grid_exponent pn law.1 (grid.symm.trans e)
  obtain ⟨v,z,h,lev,sp,rep⟩ := stretched pn hb law
  have nz : s.w ≠ 0 := by
    rw [grid]
    exact div_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast pn.ne')
  obtain ⟨_,t⟩ := character_comparison s pn per sr hol charge h lev rep
  obtain ⟨d,eq,gd⟩ := spacing_period s pn per sr nz (b := b) (by
    intro n ne
    apply sp
    rw [t]
    exact mul_ne_zero (div_ne_zero (by rwa [coeff_zero_eq_constantCoeff_apply])
      (by rw [coeff_zero_eq_constantCoeff_apply]; exact vacuum_unit s)) ((occupied_iff s n).mp ne))
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  have le := Nat.le_of_dvd dp (orderOf_dvd_of_pow_eq_one gd)
  rw [div_mul_eq_mul_div,div_le_one (by exact_mod_cast pn)]
  exact_mod_cast (Nat.mul_le_mul_left b le).trans_eq eq.symm

#print axioms pole_bound
end MonsterRoute.Heat.Twining
end

/-! A finite value at the cusp may be zero. Remove its whole
initial string of zero coefficients before comparing temperatures. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

open scoped Real UpperHalfPlane Manifold
open Function UpperHalfPlane

variable {M : ℕ}

def tailSeries (v : Series) (k : ℕ) : Series := PowerSeries.mk (fun i => coeff (i+k) v)

theorem tail_reads {v : Series} {q z : ℂ} (h : reads q v z) (ne : q ≠ 0)
    {k : ℕ} (zero : ∀ i < k, coeff i v = 0) :
    reads q (tailSeries v k) (z / q^k) := by
  have t : HasSum (fun n => coeff (n+k) v * q^(n+k)) z := by
    apply (hasSum_nat_add_iff (f := fun i => coeff i v * q^i) k).mpr
    rw [Finset.sum_eq_zero (fun i hi => by rw [zero i (mem_range.mp hi),zero_mul]),add_zero]
    exact h
  refine (t.div_const _).congr_fun (fun n => ?_)
  rw [tailSeries,coeff_mk,pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero k ne)]

theorem inverted_axis {x : ℝ} (hx : 0 < x) :
    ModularGroup.S • upper (dual x) (dual_pos hx) = upper x hx := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  change (-point (dual x))⁻¹ = point x
  exact inv_eq_of_mul_eq_one_right (by rw [neg_mul,mul_comm,dual_points hx,neg_neg])

theorem remove_zeros (a : disk 1) (nz : a ≠ 0) (pm : 0 < M)
    {v : Series} (read : ∀ y : ℝ, ∀ hy : 0 < y,
      reads (nome 1 (y/M)) v (at_zero a (upper y hy))) :
    ∃ (k : ℕ) (f : disk 1), f.val = tailSeries v k ∧ (∀ i < k, coeff i v = 0) ∧
      expansion a f (-(k:ℝ)/M) (1/M) := by
  have p : (0:ℝ) < M := by exact_mod_cast pm
  have vn : v ≠ 0 := by
    intro e
    obtain ⟨x,hx,_,h⟩ := hot_sequence a nz
    have t := (read _ (dual_pos (hx 0))).tsum_eq
    rw [e,at_zero,inverted_axis (hx 0)] at t
    simp only [map_zero,zero_mul,tsum_zero] at t
    apply h 0
    rw [← value_eq,axis_value a (hx 0),← t,mul_zero]
  let k := initial v
  have zero (i) (hi : i < k) : coeff i v = 0 := coeff_of_lt_order_toNat (φ := v) i hi
  have h (y : ℝ) (hy : 0 < y) := tail_reads (read y hy) (nome_ne _ _) zero
  let f : disk 1 := ⟨tailSeries v k,fun x hx =>
    ⟨_,by simpa only [mul_div_cancel_right₀ _ p.ne'] using h (x*M) (mul_pos hx p)⟩⟩
  refine ⟨k,f,rfl,zero,one_div_pos.mpr p,?_,?_⟩
  · change constantCoeff (tailSeries v k) ≠ 0
    rw [← coeff_zero_eq_constantCoeff_apply,tailSeries,coeff_mk,zero_add]
    exact coeff_order vn
  intro x hx
  have t := (h _ (dual_pos hx)).tsum_eq
  rw [at_zero,inverted_axis hx] at t
  have eq : (Real.exp (-(k:ℝ)/M*dual x):ℂ) = nome 1 (dual x/M)^k := by
    rw [nome,Nat.cast_one,div_one,← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  rw [axis_value a hx,eq,one_div,inv_mul_eq_div]
  change _ = _ * (∑' n, coeff n (tailSeries v k) * nome 1 (dual x/M)^n)
  rw [t,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (nome_ne _ _))]

#print axioms remove_zeros
end MonsterRoute.Heat.Twining
end

/-! Every nonzero Fourier coefficient at the inverted cusp has
frequency in (1/N)ℤ. The constant term is allowed to vanish. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

open scoped Real UpperHalfPlane Manifold
open Function UpperHalfPlane

variable {M : ℕ}

theorem leading_grid (pn : 0 < N) (pm : 0 < M) {a k : ℕ}
    (eq : (a:ℂ)/N = 1 - ((-(k:ℝ)/M:ℝ):ℂ)) : M ∣ N*k := by
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have q : (M:ℂ) ≠ 0 := by exact_mod_cast pm.ne'
  push_cast at eq
  field_simp at eq
  have e : (a:ℤ)*M - N*M = N*k := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination eq
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul,← e,← sub_mul]
  exact dvd_mul_left _ _

theorem translated_power (pm : 0 < M) (τ : ℍ) (i : ℕ) (d : M ∣ N*i) :
    Periodic.qParam M ((τ:ℂ)+N)^i = Periodic.qParam M τ ^ i := by
  obtain ⟨b,h⟩ := d
  have p : (M:ℂ) ≠ 0 := by exact_mod_cast pm.ne'
  have e : (N:ℂ)*i = (M:ℂ)*b := by exact_mod_cast h
  rw [Periodic.qParam,Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  rw [show (i:ℂ)*(2*π*Complex.I*((τ:ℂ)+N)/M) =
        (i:ℂ)*(2*π*Complex.I*(τ:ℂ)/M) + b*(2*π*Complex.I) by
        field_simp
        linear_combination e,
    Complex.exp_add,Complex.exp_nat_mul (2*π*Complex.I) b,Complex.exp_two_pi_mul_I,one_pow,mul_one]

theorem finite_period (s : Sample g N) (pn : 0 < N) (pm : 0 < M) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {a : ℕ} (grid : s.w = (a:ℂ)/N)
    {d : disk 1} (id : d = characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pn,per⟩))
    (period : Periodic (at_zero d ∘ ofComplex) (M:ℝ))
    (smooth : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (at_zero d))
    (bounded : IsBoundedAtImInfty (at_zero d))
    (τ σ : ℍ) (step : (σ:ℂ) = (τ:ℂ)+N) : at_zero d σ = at_zero d τ := by
  subst d
  let fin := isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pn,per⟩
  let d := characterDisk sr g fin
  let v := qExpansion (M:ℝ) (at_zero d)
  have p : (0:ℝ) < M := by exact_mod_cast pm
  have read (y : ℝ) (hy : 0 < y) :
      reads (nome 1 (y/M)) v (at_zero d (upper y hy)) := by
    simpa only [smul_eq_mul,axis_param hy p] using!
      hasSum_qExpansion p period smooth bounded (upper y hy)
  obtain ⟨k,f,eq,zero,law⟩ := remove_zeros d (character_nonzero sr g fin) pm read
  have dk := leading_grid pn pm (grid.symm.trans (expansion_weight s pn per sr hol charge law))
  have support (i : ℕ) (ne : coeff i v ≠ 0) : M ∣ N*i := by
    have le : k ≤ i := le_of_not_gt (fun h => ne (zero i h))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    have dj := cusp_grid s pn pm per sr hol charge law j (by
      rw [eq,tailSeries,coeff_mk,add_comm]; exact ne)
    rw [mul_add]
    exact dvd_add dk dj
  rw [← (hasSum_qExpansion p period smooth bounded σ).tsum_eq,
    ← (hasSum_qExpansion p period smooth bounded τ).tsum_eq]
  apply tsum_congr
  intro i
  change coeff i v • _ = coeff i v • _
  by_cases ne : coeff i v = 0
  · rw [ne,zero_smul,zero_smul]
  rw [step,translated_power pm τ i (support i ne)]

#print axioms finite_period
end MonsterRoute.Heat.Twining
end
