import VOA.Core.AutFromGenerators
import VOA.Modules.Translation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! The parity sign from the axis commutator, its two low null vectors,
and finite-dimensional orthogonal subtraction in each ordinary grade.
The hypotheses are explicit and apply to any complex VOA.
See IsingSign.md for the argument, source and interfaces. -/

/-! ## KeepModes -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Use linear maps in the second argument. -/
def Y (W : VertexOperatorAlgebra V) (a : V) (n : ℤ) := mode (W.Y a) n

def A (W : VertexOperatorAlgebra V) (e : V) (j : ℤ) := Y W e (j+1)

abbrev H (W : VertexOperatorAlgebra V) (e : V) := A W e 0

variable (W : VertexOperatorAlgebra V)

@[simp] theorem Y_zero (n : ℤ) : Y W 0 n = 0 := by rw [Y,map_zero]; rfl
@[simp] theorem Y_vac (n : ℤ) (x : V) :
    Y W W.vacuum n x = if n = -1 then x else 0 :=
  (adjointModule W).toWeakModule.act_vacuum n x
theorem Y_scale (a : V) (c : ℂ) (n : ℤ) (x : V) :
    Y W (c • a) n x = c • Y W a n x := by
  rw [Y, map_smul, mode_smul, LinearMap.smul_apply, Y]
theorem Y_add (a b : V) (n : ℤ) (x : V) :
    Y W (a+b) n x = Y W a n x + Y W b n x := by
  rw [Y, map_add, mode_add, LinearMap.add_apply, Y, Y]

theorem gen_comm (a b x : V) (m n : ℤ) :
    Y W a m (Y W b n x) - Y W b n (Y W a m x) =
      ∑ᶠ i : ℤ, cbz m i • Y W (Y W a i b) (m+n-i) x := by
  have h := (adjointModule W).toWeakModule.jacobi a b x 0 m n
  rw [finsum_eq_single _ (0 : ℤ)
    (fun i hi => by rw [cbz_zero_left, ite_eq_right hi, mul_zero, zero_smul])] at h
  simp only [cbz_zero_left, mul_one, add_zero, zero_add, sub_zero,
    negOnePow, Even.zero, ite_true, one_smul] at h
  exact h

theorem four_comm (a b x : V) (m n : ℤ)
    (hi : ∀ k : ℤ, 4 ≤ k → Y W a k b = 0) :
    Y W a m (Y W b n x) - Y W b n (Y W a m x) =
      Y W (Y W a 0 b) (m+n) x + (m : ℂ) • Y W (Y W a 1 b) (m+n-1) x +
      cbz m 2 • Y W (Y W a 2 b) (m+n-2) x +
      cbz m 3 • Y W (Y W a 3 b) (m+n-3) x := by
  rw [gen_comm]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0,1,2,3} : Finset ℤ)) (by
    intro i h
    change cbz m i • Y W (Y W a i b) (m+n-i) x ≠ 0 at h
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra hn
    rcases lt_or_ge i 0 with hneg | hpos
    · exact h (by rw [cbz_apply_neg _ hneg, zero_smul])
    · exact h (by rw [hi i (by omega), Y_zero, LinearMap.zero_apply, smul_zero]))]
  have h0 : cbz m 0 = 1 := by simp [cbz]
  have h1 : cbz m 1 = (m : ℂ) := by norm_num [cbz, gBinom]
  simp [h0,h1,add_assoc]

/-- The only local input needed for the axis commutators. -/
structure Axis (e : V) : Prop where
  mul : Y W e 1 e = (2 : ℂ) • e
  two : Y W e 2 e = 0
  three : Y W e 3 e = (1/4 : ℂ) • W.vacuum
  high : ∀ k : ℤ, 4 ≤ k → Y W e k e = 0

variable {W} {e : V}

theorem Axis.direct (a : Axis W e) (i j : ℤ) (x : V) :
    A W e i (A W e j x) - A W e j (A W e i x) =
      Y W (Y W e 0 e) (i+j+2) x + (((i:ℂ)+1)*2) • A W e (i+j) x +
      (if i+j = 0 then (cbz (i+1) 3 / 4) • x else 0) := by
  rw [A,A,four_comm W e e x _ _ a.high, a.mul, a.two, a.three, Y_scale, Y_zero,
    LinearMap.zero_apply, smul_zero, add_zero, Y_scale, Y_vac, A,
    show i+1+(j+1)-3 = i+j-1 by omega, show i+1+(j+1)-1 = i+j+1 by omega,
    show i+1+(j+1) = i+j+2 by omega, Int.cast_add, Int.cast_one, smul_smul]
  by_cases h : i+j=0
  · rw [h, ite_eq_left (by omega), ite_eq_left rfl, smul_smul]
    module
  · rw [ite_eq_right (by omega), ite_eq_right h, smul_zero, smul_zero]

/-- Antisymmetry cancels the unknown zero product. -/
theorem Axis.comm (a : Axis W e) (i j : ℤ) (x : V) :
    A W e i (A W e j x) - A W e j (A W e i x) =
      ((i:ℂ)-(j:ℂ)) • A W e (i+j) x +
      (if i+j=0 then (((i:ℂ)^3-i)/24) • x else 0) := by
  have f := a.direct i j x
  have g := a.direct j i x
  rw [add_comm j i] at g
  by_cases h : i+j=0
  · rw [ite_eq_left h] at f g ⊢
    have hj : j = -i := by omega
    subst j
    have p (m : ℤ) : cbz (m+1) 3 =
        (((m:ℂ)+1)*(m:ℂ)*((m:ℂ)-1))/6 := by
      norm_num [cbz,gBinom,Finset.prod_range_succ,Nat.factorial]
      ring_nf
      simp
    rw [p] at f g
    push_cast at f g ⊢
    linear_combination (norm := module) (1/2:ℂ) • f - (1/2:ℂ) • g
  · rw [ite_eq_right h] at f g ⊢
    linear_combination (norm := module) (1/2:ℂ) • f - (1/2:ℂ) • g

theorem Axis.shift (a : Axis W e) (j : ℤ) (x : V) :
    H W e (A W e j x) = A W e j (H W e x) - (j:ℂ) • A W e j x := by
  have h := a.comm 0 j x
  simp at h
  unfold H
  linear_combination (norm := module) h

#print axioms Axis.comm
end
end MonsterRoute.Ising

/-! ## Geom -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Orthogonal subtraction on a finite subspace, with no topology.
The sesquilinear pairing is real linear into the complex dual.
Anisotropy forces injectivity there, hence surjectivity by dimension. -/
theorem subtract_finite (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (strict : ∀ x, B x x = 0 → x = 0)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] (x : V) :
    ∃ y ∈ S, ∀ z ∈ S, B (x-y) z = 0 := by
  classical
  let f : S →ₗ[ℝ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun y => (B y).comp S.subtype
      map_add' := by
        intro y z
        ext t
        simp
      map_smul' := by
        intro r y
        ext t
        change B ((r:ℂ) • y.val) t = (r:ℂ) • B y.val t
        rw [map_smulₛₗ, Complex.conj_ofReal, LinearMap.smul_apply] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    apply Subtype.ext
    apply strict
    exact LinearMap.congr_fun hy y
  let b := Module.Basis.ofVectorSpace ℂ S
  have dim := (b.toDualEquiv.restrictScalars ℝ).finrank_eq
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨y,hy⟩ := sur ((B x).comp S.subtype)
  refine ⟨y, y.property, fun z hz => ?_⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (LinearMap.congr_fun hy ⟨z,hz⟩).symm

/-- All positivity used below is expressed by the diagonal implication.
Ordinary degrees are orthogonal and the axis modes are adjoints. -/
structure Geometry (W : VertexOperatorAlgebra V) (e : V) where
  B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  strict : ∀ x, B x x = 0 → x = 0
  grade : ∀ {i j : ℤ} {x y : V}, x ∈ W.grading i → y ∈ W.grading j →
    i ≠ j → B x y = 0
  adj : ∀ i x y, B (A W e i x) y = B x (A W e (-i) y)

variable {W : VertexOperatorAlgebra V} {e : V}

/-- Ordinary degree wise subtraction suffices for any span of homogeneous vectors. -/
theorem Geometry.subtract (G : Geometry W e) (s : Set V)
    (graded : ∀ y ∈ s, ∃ j, y ∈ W.grading j) {i : ℤ} {x : V} (hx : x ∈ W.grading i) :
    ∃ u ∈ Submodule.span ℂ s, x-u ∈ W.grading i ∧
      ∀ y ∈ Submodule.span ℂ s, G.B (x-u) y = 0 := by
  let T := Submodule.span ℂ s
  let K := W.grading i ⊓ T
  haveI : FiniteDimensional ℂ (W.grading i) := W.finrank i
  haveI : FiniteDimensional ℂ K :=
    FiniteDimensional.of_injective (Submodule.inclusion (show K ≤ W.grading i from inf_le_left))
      (Submodule.inclusion_injective _)
  obtain ⟨u,hu,h⟩ := subtract_finite G.B G.strict K x
  have hxu := (W.grading i).sub_mem hx hu.1
  refine ⟨u, hu.2, hxu, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj⟩ := graded y hy
    by_cases he : i = j
    · subst j
      exact h y ⟨hj, Submodule.subset_span hy⟩
    · exact G.grade hxu hj he
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

#print axioms Geometry.subtract
end
end MonsterRoute.Ising

/-! ## Colour -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
open scoped ComplexConjugate
set_option maxHeartbeats 750000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {e : V}

/-- We only track the parity of a Kac label. Zero denotes the plus sign. -/
def tone (m : ℤ) : ZMod 2 := (m : ZMod 2) + 1

def b (m : ℤ) : ℂ := ((m : ℂ)^2-1)/48

theorem tone_of_shift {m n i j : ℤ} (h : b m + i = b n + j) : tone m = tone n := by
  unfold b at h
  have e : (m:ℂ)^2 + 48 * i = (n:ℂ)^2 + 48 * j := by
    linear_combination 48 * h
  have eq : m^2 + 48*i = n^2 + 48*j := by exact_mod_cast e
  have z := congrArg (fun a : ℤ => (a : ZMod 2)) eq
  push_cast at z
  rw [show (48 : ZMod 2) = 0 by decide, zero_mul, zero_mul, add_zero, add_zero] at z
  have sq2 : ∀ x : ZMod 2, x^2 = x := by decide
  rw [sq2, sq2] at z
  unfold tone
  rw [z]

structure Highest (W : VertexOperatorAlgebra V) (e x : V) (a : ℂ) : Prop where
  eigen : H W e x = a • x
  kill : ∀ j : ℤ, 0 < j → A W e j x = 0

inductive Word (W : VertexOperatorAlgebra V) (e : V) (p : ZMod 2) : V → Prop
  | top {x : V} (i m : ℤ) (hx : x ∈ W.grading i) (h : Highest W e x (b m))
      (hp : tone m = p) : Word W e p x
  | act {x : V} (j : ℤ) (hx : Word W e p x) : Word W e p (A W e j x)

def sector (W : VertexOperatorAlgebra V) (e : V) (p : ZMod 2) :=
  Submodule.span ℂ {x | Word W e p x}

variable {p q : ZMod 2} {x y : V}

theorem Word.mem (h : Word W e p x) : x ∈ sector W e p :=
  Submodule.subset_span h

theorem Word.degree (h : Word W e p x) (he : e ∈ W.grading 2) :
    ∃ i, x ∈ W.grading i := by
  induction h with
  | top i m hx _ _ => exact ⟨i,hx⟩
  | act j _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨_, W.toPreVertexAlgebra.smul_mem_grading he hi (j+1)⟩

theorem Word.eigen (h : Word W e p x) (a : Axis W e) :
    ∃ m i : ℤ, tone m = p ∧ H W e x = (b m + i) • x := by
  induction h with
  | top i m _ hx hp => exact ⟨m,0,hp,by simpa using hx.eigen⟩
  | act j _ ih =>
    obtain ⟨m,i,hp,hi⟩ := ih
    refine ⟨m,i-j,hp,?_⟩
    rw [a.shift, hi, map_smul, Int.cast_sub]
    module

theorem sector_act (h : x ∈ sector W e p) (j : ℤ) : A W e j x ∈ sector W e p := by
  induction h using Submodule.span_induction with
  | mem x hx => exact (Word.act j hx).mem
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem Geometry.apart_word (G : Geometry W e) (a : Axis W e) (hp : p ≠ q)
    (hx : Word W e p x) (hy : Word W e q y) : G.B x y = 0 := by
  obtain ⟨m,i,rfl,hm⟩ := hx.eigen a
  obtain ⟨n,j,rfl,hn⟩ := hy.eigen a
  have h : G.B (H W e x) y = G.B x (H W e y) := by simpa using G.adj 0 x y
  rw [hm,hn,map_smulₛₗ,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at h
  have hr : conj (b m + i) = b m + i := by simp [b,map_ofNat]
  rw [hr] at h
  by_contra hne
  exact hp (tone_of_shift (mul_right_cancel₀ hne h))

theorem Geometry.apart (G : Geometry W e) (a : Axis W e) (hp : p ≠ q)
    (hx : x ∈ sector W e p) (hy : y ∈ sector W e q) : G.B x y = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add _ _ _ _ h k => rw [map_add, LinearMap.add_apply,h,k,zero_add]
  | smul _ _ _ h => rw [map_smulₛₗ, LinearMap.smul_apply,h,smul_zero]
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact G.apart_word a hp hx hy
    | zero => rw [map_zero]
    | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
    | smul _ _ _ h => rw [map_smul,h,smul_zero]

theorem Geometry.disjoint (G : Geometry W e) (a : Axis W e) :
    Disjoint (sector W e 0) (sector W e 1) := by
  rw [Submodule.disjoint_def]
  exact fun _ hx hy => G.strict _ (G.apart a zero_ne_one hx hy)

/-- Orthogonal reduction only needs stability under all axis modes. -/
def perp (G : Geometry W e) (p : ZMod 2) : Submodule ℂ V where
  carrier := {x | ∀ y ∈ sector W e p, G.B x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [map_add, LinearMap.add_apply, hx z hz, hy z hz, zero_add]
  smul_mem' := by
    intro c x hx z hz
    rw [map_smulₛₗ, LinearMap.smul_apply, hx z hz, smul_zero]

theorem perp_act {G : Geometry W e} (h : x ∈ perp G p) (j : ℤ) : A W e j x ∈ perp G p := by
  intro y hy
  rw [G.adj]
  exact h _ (sector_act hy _)

theorem perp_zero {G : Geometry W e} (h : x ∈ perp G p) (k : x ∈ sector W e p) :
    x = 0 := G.strict x (h _ k)

#print axioms Geometry.disjoint
end
end MonsterRoute.Ising

/-! ## Split -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
open scoped ComplexConjugate
set_option maxHeartbeats 700000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {e x : V} {p : ZMod 2}

def D (W : VertexOperatorAlgebra V) (e : V) (c : ℂ) : V →ₗ[ℂ] V :=
  H W e - c • LinearMap.id

theorem D_apply (c : ℂ) (x : V) : D W e c x = H W e x - c • x := rfl

theorem D_comm (a b : ℂ) (x : V) : D W e a (D W e b x) = D W e b (D W e a x) := by
  simp only [D_apply, map_sub, map_smul]
  module

theorem D_mem (hx : x ∈ sector W e p) (c : ℂ) : D W e c x ∈ sector W e p :=
  Submodule.sub_mem _ (sector_act hx 0) (Submodule.smul_mem _ c hx)

theorem D_perp {G : Geometry W e} (hx : x ∈ perp G p) (c : ℂ) : D W e c x ∈ perp G p :=
  Submodule.sub_mem _ (perp_act hx 0) (Submodule.smul_mem _ c hx)

theorem D_grade (he : e ∈ W.grading 2) {i : ℤ} (hx : x ∈ W.grading i)
    (c : ℂ) : D W e c x ∈ W.grading i := by
  have h := W.toPreVertexAlgebra.smul_mem_grading he hx 1
  rw [show 2+i-1-1=i by omega] at h
  exact Submodule.sub_mem _ h (Submodule.smul_mem _ c hx)

theorem D_kill (a : Axis W e) (h : ∀ j : ℤ, 0 < j → A W e j x = 0)
    (c : ℂ) (j : ℤ) (hj : 0 < j) : A W e j (D W e c x) = 0 := by
  have k := a.shift j x
  rw [h j hj, map_zero, smul_zero, sub_zero] at k
  rw [D_apply, map_sub, map_smul, h j hj, ← k, smul_zero, sub_zero]

theorem D_adjoint (G : Geometry W e) (m : ℤ) (x y : V) :
    G.B (D W e (b m) x) y = G.B x (D W e (b m) y) := by
  rw [D_apply,D_apply,map_sub,LinearMap.sub_apply,map_smulₛₗ,LinearMap.smul_apply,
    map_sub,map_smul,G.adj]
  simp [b,map_ofNat]

theorem split_highest (G : Geometry W e) (a : Axis W e) (he : e ∈ W.grading 2)
    {i m n : ℤ} (hx : x ∈ W.grading i) (hm : tone m = p) (hn : tone n = p)
    (hk : ∀ j : ℤ, 0 < j → A W e j x = 0)
    (hf : D W e (b m) (D W e (b n) x) = 0) :
    x ∈ sector W e p := by
  have eigen {v : V} {k : ℤ} (hv : v ∈ W.grading i) (hp : tone k = p)
      (kill : ∀ j : ℤ, 0 < j → A W e j v = 0) (eq : D W e (b k) v = 0) :
      v ∈ sector W e p :=
    (Word.top i k hv ⟨sub_eq_zero.mp eq,kill⟩ hp).mem
  by_cases h : b m = b n
  · rw [h] at hf
    apply eigen hx hn hk
    apply G.strict
    rw [D_adjoint,hf,map_zero]
  have h1 := eigen (D_grade he hx (b n)) hm (D_kill a hk _) hf
  have h2 := eigen (D_grade he hx (b m)) hn (D_kill a hk _) ((D_comm _ _ _).trans hf)
  have h3 := (sector W e p).smul_mem ((b m-b n)⁻¹) ((sector W e p).sub_mem h1 h2)
  rw [show D W e (b n) x - D W e (b m) x = (b m-b n) • x by
    rw [D_apply,D_apply]
    module, inv_smul_smul₀ (sub_ne_zero.mpr h)] at h3
  exact h3

/-- Test annihilation and the scalar polynomial modulo the desired sector.
One orthogonal subtraction removes the modulus in both statements. -/
theorem sector_of_mod (G : Geometry W e) (a : Axis W e) (he : e ∈ W.grading 2)
    {i m n : ℤ} (hx : x ∈ W.grading i) (hm : tone m = p) (hn : tone n = p)
    (hk : ∀ j : ℤ, 0 < j → A W e j x ∈ sector W e p)
    (hf : D W e (b m) (D W e (b n) x) ∈ sector W e p) :
    x ∈ sector W e p := by
  obtain ⟨u,hu,hxu,hp⟩ := G.subtract {v | Word W e p v}
    (fun _ h => Word.degree h he) hx
  change u ∈ sector W e p at hu
  change x-u ∈ perp G p at hp
  have hz : x-u ∈ sector W e p := by
    apply split_highest G a he hxu hm hn
    · intro j hj
      apply perp_zero (perp_act hp j)
      rw [map_sub]
      exact Submodule.sub_mem _ (hk j hj) (sector_act hu _)
    · apply perp_zero (D_perp (D_perp hp _) _)
      rw [map_sub,map_sub]
      exact Submodule.sub_mem _ hf (D_mem (D_mem hu _) _)
  simpa only [sub_add_cancel] using (sector W e p).add_mem hz hu

#print axioms sector_of_mod
end
end MonsterRoute.Ising

/-! ## Null -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
open scoped ComplexConjugate
set_option maxHeartbeats 850000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {e x v : V} {h a : ℂ}

theorem first_comm (W : VertexOperatorAlgebra V) (e x v : V) (m n : ℤ)
    (cut : ∀ i : ℤ, 2 ≤ i → cbz m i • Y W (Y W e i x) (m+n-i) v = 0) :
    Y W e m (Y W x n v) - Y W x n (Y W e m v) =
      Y W (Y W e 0 x) (m+n) v + (m:ℂ) • Y W (Y W e 1 x) (m+n-1) v := by
  rw [gen_comm, finsum_eq_sum_of_support_subset _ (s := ({0,1} : Finset ℤ)) (by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
    by_contra hn
    rcases lt_or_ge i 0 with hneg | hpos
    · exact hi (by rw [cbz_apply_neg _ hneg, zero_smul])
    · exact hi (cut i (by omega)))]
  rw [Finset.sum_insert (by norm_num), Finset.sum_singleton, cbz_zero, one_smul, sub_zero,
    show cbz m 1 = (m:ℂ) by norm_num [cbz,gBinom]]

theorem derivative (hx : H W e x = h • x) (r : ℤ) (v : V) :
    Y W (A W e (-1) x) (r+1) v =
      H W e (Y W x r v) - Y W x r (H W e v) - h • Y W x r v := by
  have k := first_comm W e x v 1 r (fun i hi => by
    rw [cbz_lt (by omega) (by omega), zero_smul])
  change Y W e 1 x = _ at hx
  rw [hx,Y_scale,Int.cast_one,one_smul,show 1+r-1=r by omega,add_comm 1 r] at k
  change Y W (Y W e 0 x) _ _ = Y W e 1 _ - Y W x r (Y W e 1 v) - _
  exact (eq_sub_of_add_eq k.symm)

theorem Highest.comm (hx : Highest W e x h) (j r : ℤ) (v : V) :
    A W e j (Y W x r v) - Y W x r (A W e j v) =
      H W e (Y W x (r+j) v) - Y W x (r+j) (H W e v) +
        ((j:ℂ)*h) • Y W x (r+j) v := by
  have k := first_comm W e x v (j+1) r (fun i hi => by
    have hz : Y W e i x = 0 := by
      simpa only [A, sub_add_cancel] using hx.kill (i-1) (by omega)
    rw [hz,Y_zero,LinearMap.zero_apply,smul_zero])
  have he : Y W e 1 x = h • x := hx.eigen
  rw [he,Y_scale,show j+1+r-1=r+j by omega,show j+1+r=r+j+1 by omega] at k
  change _ = Y W (A W e (-1) x) _ _ + _ at k
  rw [derivative hx.eigen,Int.cast_add,Int.cast_one] at k
  exact k.trans (by module)

theorem derivative_top (hx : H W e x = h • x) (hv : H W e v = a • v) (r : ℤ) :
    Y W (A W e (-1) x) (r+1) v = D W e (a+h) (Y W x r v) := by
  rw [derivative hx,hv,map_smul,D_apply]
  module

theorem derivative_two (ax : Axis W e) (hx : H W e x = h • x)
    (hv : H W e v = a • v) (r : ℤ) :
    Y W (A W e (-1) (A W e (-1) x)) (r+2) v =
      D W e (a+(h+1)) (D W e (a+h) (Y W x r v)) := by
  have h' : H W e (A W e (-1) x) = (h+1) • A W e (-1) x := by
    rw [ax.shift, hx, map_smul, Int.cast_neg, Int.cast_one]
    module
  rw [show r+2=r+1+1 by omega, derivative_top h' hv, derivative_top hx hv]

theorem Geometry.zero_of_killed (G : Geometry W e) {y : V} {j : ℤ}
    (hy : A W e j y = 0) (eq : y = A W e (-j) x) : y = 0 := by
  apply G.strict
  have z := G.adj j y x
  rw [hy,map_zero,LinearMap.zero_apply,← eq] at z
  exact z.symm

theorem null_one (G : Geometry W e) (ax : Axis W e) (hx : Highest W e x 0) :
    A W e (-1) x = 0 := by
  apply G.zero_of_killed (j := 1) _ (x := x) rfl
  have k := ax.comm 1 (-1) x
  rw [hx.kill 1 (by norm_num),map_zero,sub_zero,show (1:ℤ)+(-1)=0 by norm_num,
    show A W e 0 x = (0:ℂ) • x from hx.eigen] at k
  simpa using k

theorem null_two (G : Geometry W e) (ax : Axis W e) (hx : Highest W e x h)
    (k : ℂ) (e1 : 4*h+2=3*k) (e2 : 6*h=k*(4*h+1/4)) :
    A W e (-1) (A W e (-1) x) = k • A W e (-2) x := by
  have h0 : A W e 0 x = h • x := hx.eigen
  have h1 : A W e 0 (A W e (-1) x) = (h+1) • A W e (-1) x := by
    rw [ax.shift,hx.eigen,map_smul,Int.cast_neg,Int.cast_one]
    module
  have k11 := ax.comm 1 (-1) x
  have k11' := ax.comm 1 (-1) (A W e (-1) x)
  have k12 := ax.comm 1 (-2) x
  have k21 := ax.comm 2 (-1) x
  have k21' := ax.comm 2 (-1) (A W e (-1) x)
  have k22 := ax.comm 2 (-2) x
  norm_num [hx.kill 1 (by norm_num),hx.kill 2 (by norm_num),h0,h1] at k11 k11' k12 k21 k21' k22
  rw [k11,map_smul,map_smul] at k11'
  rw [k21,map_zero,k11] at k21'
  let y := A W e (-1) (A W e (-1) x) - k • A W e (-2) x
  have z1 : A W e 1 y = 0 := by
    dsimp only [y]
    rw [map_sub,map_smul,k12]
    linear_combination (norm := module) k11' + e1 • (A W e (-1) x)
  have z2 : A W e 2 y = 0 := by
    dsimp only [y]
    rw [map_sub,map_smul,k22]
    linear_combination (norm := module) k21' + e2 • x
  apply sub_eq_zero.mp
  apply G.strict
  change G.B y (A W e (-1) (A W e (-1) x) - k • A W e (-2) x) = 0
  have b1 := G.adj 1 y (A W e (-1) x)
  have b2 := G.adj 2 y x
  rw [z1,map_zero,LinearMap.zero_apply] at b1
  rw [z2,map_zero,LinearMap.zero_apply] at b2
  rw [map_sub,map_smul,← b1,← b2,smul_zero,sub_self]

#print axioms Highest.comm
#print axioms null_one
#print axioms null_two
end
end MonsterRoute.Ising

/-! ## BPZ -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
set_option maxHeartbeats 850000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {e x v : V} {h a : ℂ} {p : ZMod 2}

theorem truncate (W : VertexOperatorAlgebra V) (x v : V) :
    ∃ n : ℤ, ∀ k, n ≤ k → Y W x k v = 0 :=
  (adjointModule W).toWeakModule.truncation x v

/-- Pair-free version of the first two terms of a normal product.
A linear map killing all earlier output and its axis descendants
leaves only two surviving right terms. -/
theorem project_normal {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : V →ₗ[ℂ] M) (r : ℤ) (hv : Highest W e v a)
    (early : ∀ s : ℤ, r < s → ∀ j, f (A W e j (Y W x s v)) = 0) :
    f (Y W (A W e (-2) x) (r+2) v) =
      f (Y W x (r+1) (A W e (-1) v)) + a • f (Y W x r v) := by
  let t (i : ℤ) := (negOnePow i * cbz (-1) i) •
    (Y W e (-1-i) (Y W x (r+2+i) v) - negOnePow (-1) •
      Y W x (-1+(r+2)-i) (Y W e i v))
  have it : Y W (A W e (-2) x) (r+2) v = ∑ᶠ i, t i :=
    module_iterate0 (adjointModule W).toWeakModule e x v (-1) (r+2)
  have zero (i : ℤ) (hi : 2 ≤ i) : Y W e i v = 0 := by
    simpa only [A, sub_add_cancel] using hv.kill (i-1) (by omega)
  obtain ⟨n,hn⟩ := truncate W x v
  have fin : (Function.support t).Finite := by
    apply (Set.finite_Icc (0:ℤ) (max 1 (n-r))).subset
    intro i hi
    rw [Function.mem_support] at hi
    constructor
    · by_contra k
      exact hi (by simp only [t,cbz_apply_neg _ (by omega : i < 0),mul_zero,zero_smul])
    · by_contra k
      exact hi (by simp only [t,hn (r+2+i) (by omega),zero i (by omega),
        map_zero,smul_zero,sub_zero])
  have ep (i : ℤ) (hi : 0 ≤ i) : f (Y W e (-1-i) (Y W x (r+2+i) v)) = 0 := by
    simpa only [A,show -2-i+1 = -1-i by omega] using
      early (r+2+i) (by omega) (-2-i)
  rw [it,map_finsum f fin]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0,1} : Finset ℤ)) (by
    intro i hi
    change f (t i) ≠ 0 at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hn'
    rcases lt_or_ge i 0 with k | k
    · exact hi (by simp [t,cbz_apply_neg _ k])
    · exact hi (by simp only [t,zero i (by omega),map_zero,smul_zero,sub_zero,
        map_smul,ep i k]) )]
  have h0 := ep 0 le_rfl
  have h1 := ep 1 (by omega)
  have hH : Y W e 1 v = a • v := hv.eigen
  rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
  dsimp only [t]
  simp only [map_smul,map_sub,h0,h1,hH,map_zero]
  rw [show -1 + (r+2) - 0 = r+1 by omega, show -1 + (r+2) - 1 = r by omega]
  norm_num [negOnePow,cbz,gBinom,A]

theorem early_kill (hx : Highest W e x h) (hv : Highest W e v a)
    (r : ℤ) (early : ∀ s : ℤ, r < s → Y W x s v ∈ sector W e p)
    (j : ℤ) (hj : 0 < j) : A W e j (Y W x r v) ∈ sector W e p := by
  have k := hx.comm j r v
  rw [hv.kill j hj, map_zero, sub_zero, hv.eigen, map_smul] at k
  rw [k]
  have mem := early (r+j) (by omega)
  exact Submodule.add_mem _ (Submodule.sub_mem _ (sector_act mem 0)
    (Submodule.smul_mem _ _ mem)) (Submodule.smul_mem _ _ mem)

theorem project_second (hx : Highest W e x h) (hv : Highest W e v a)
    (r : ℤ) (early : ∀ s : ℤ, r < s → Y W x s v ∈ sector W e p) :
    (sector W e p).mkQ (Y W (A W e (-2) x) (r+2) v) =
      (sector W e p).mkQ (a • Y W x r v - D W e (a+h) (Y W x r v)) := by
  let f := (sector W e p).mkQ
  have kills (s : ℤ) (hs : r < s) (j : ℤ) : f (A W e j (Y W x s v)) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).mpr (sector_act (early s hs) j)
  rw [project_normal _ r hv kills]
  have k := hx.comm (-1) (r+1) v
  rw [show r+1+(-1)=r by omega,hv.eigen,map_smul,Int.cast_neg,Int.cast_one] at k
  have g := congrArg f k
  rw [map_sub,kills (r+1) (by omega)] at g
  change f _ + a • f _ = f _
  rw [D_apply]
  simp only [map_add,map_sub,map_smul] at g ⊢
  linear_combination (norm := module) -g

/-- A true vector identity in the original space modulo the target span. -/
theorem bpz (ax : Axis W e) (hx : Highest W e x h) (hv : Highest W e v a)
    (r : ℤ) (early : ∀ s : ℤ, r < s → Y W x s v ∈ sector W e p)
    (k : ℂ) (null : A W e (-1) (A W e (-1) x) = k • A W e (-2) x) :
    D W e (a+(h+1)) (D W e (a+h) (Y W x r v)) -
      k • (a • Y W x r v - D W e (a+h) (Y W x r v)) ∈ sector W e p := by
  have eq := derivative_two ax hx.eigen hv.eigen r
  rw [null,Y_scale] at eq
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (sector W e p).mkQ _ = 0
  rw [← eq,map_sub,map_smul,project_second hx hv r early,map_smul,sub_self]

#print axioms bpz
end
end MonsterRoute.Ising

/-! ## Transfer -/
namespace MonsterRoute.Ising
noncomputable section
open VOA
set_option maxHeartbeats 850000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {e x v : V} {h : ℂ} {p : ZMod 2} {d : ℤ}

inductive Kind : ℂ → ℤ → Prop
  | zero : Kind 0 0
  | spin : Kind (1/16) 3
  | energy : Kind (1/2) 4

theorem plus_tone (m d : ℤ) : tone (m+d) = tone m + (d : ZMod 2) := by
  unfold tone
  push_cast
  ring

theorem minus_tone (m d : ℤ) : tone (m-d) = tone m + (d : ZMod 2) := by
  have eq : ∀ x : ZMod 2, -x = x := by decide
  unfold tone
  push_cast
  rw [sub_eq_add_neg,eq]
  ring

theorem polynomial (G : Geometry W e) (ax : Axis W e)
    (kind : Kind h d) (hx : Highest W e x h) {m : ℤ} (hv : Highest W e v (b m))
    (r : ℤ) (early : ∀ s : ℤ, r < s → Y W x s v ∈ sector W e p) :
    D W e (b (m+d)) (D W e (b (m-d)) (Y W x r v)) ∈ sector W e p := by
  cases kind with
  | zero =>
    have k := derivative_top hx.eigen hv.eigen r
    rw [null_one G ax hx,Y_zero,LinearMap.zero_apply,add_zero] at k
    rw [add_zero,sub_zero,← k,map_zero]
    exact Submodule.zero_mem _
  | spin =>
    have k := bpz ax hx hv r early _ (null_two G ax hx (3/4) (by norm_num) (by norm_num))
    convert k using 1
    simp only [D_apply,map_sub,map_smul,b]
    push_cast
    module
  | energy =>
    have k := bpz ax hx hv r early _ (null_two G ax hx (4/3) (by norm_num) (by norm_num))
    convert k using 1
    simp only [D_apply,map_sub,map_smul,b]
    push_cast
    module

/-- Descend from truncation, subtracting the allowed sector grade by grade. -/
theorem transfer_top (G : Geometry W e) (ax : Axis W e) (he : e ∈ W.grading 2)
    (kind : Kind h d) (gx : x ∈ W.grading 2) (hx : Highest W e x h)
    {m i : ℤ} (gv : v ∈ W.grading i) (hv : Highest W e v (b m)) (r : ℤ) :
    Y W x r v ∈ sector W e (tone m + d) := by
  obtain ⟨N,hN⟩ := truncate W x v
  suffices ∀ n : ℕ, ∀ s : ℤ, N - n ≤ s → Y W x s v ∈ sector W e (tone m + d) from
    this (N-r).toNat r (by omega)
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [hN s (by omega)]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro s hs
    have early (t : ℤ) (ht : s < t) := ih t (by omega)
    exact sector_of_mod G ax he (W.toPreVertexAlgebra.smul_mem_grading gx gv s)
      (plus_tone m d) (minus_tone m d) (early_kill hx hv s early)
      (polynomial G ax kind hx hv s early)

theorem transfer_word (G : Geometry W e) (ax : Axis W e) (he : e ∈ W.grading 2)
    (kind : Kind h d) (gx : x ∈ W.grading 2) (hx : Highest W e x h)
    (hv : Word W e p v) (r : ℤ) :
    Y W x r v ∈ sector W e (p + d) := by
  induction hv generalizing r with
  | top i m gv hv hp =>
    subst p
    exact transfer_top G ax he kind gx hx gv hv r
  | @act v j hv ih =>
    obtain ⟨m,i,_,eig⟩ := hv.eigen ax
    have k := hx.comm j r v
    rw [eig,map_smul] at k
    rw [show Y W x r (A W e j v) = A W e j (Y W x r v) -
      (H W e (Y W x (r+j) v) - (b m + i) • Y W x (r+j) v +
        ((j:ℂ)*h) • Y W x (r+j) v) by rw [← k, sub_sub_cancel]]
    exact Submodule.sub_mem _ (sector_act (ih _) _) (Submodule.add_mem _
      (Submodule.sub_mem _ (sector_act (ih _) 0) (Submodule.smul_mem _ _ (ih _)))
      (Submodule.smul_mem _ _ (ih _)))

theorem transfer (G : Geometry W e) (ax : Axis W e) (he : e ∈ W.grading 2)
    (kind : Kind h d) (gx : x ∈ W.grading 2) (hx : Highest W e x h)
    (hv : v ∈ sector W e p) (r : ℤ) :
    Y W x r v ∈ sector W e (p + d) := by
  induction hv using Submodule.span_induction with
  | mem _ h => exact transfer_word G ax he kind gx hx h r
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

#print axioms transfer
end
end MonsterRoute.Ising

/-! ## Sign -/
namespace MonsterRoute.Ising
noncomputable section
open VOA VOA.AutGen
set_option maxHeartbeats 700000
set_option Elab.async false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {e x y : V} {p : ZMod 2}

def Moves (W : VertexOperatorAlgebra V) (e : V) (p : ZMod 2) (x : V) : Prop :=
  ∀ q n v, v ∈ sector W e q → Y W x n v ∈ sector W e (q+p)

theorem axis_moves (W : VertexOperatorAlgebra V) (e : V) : Moves W e 0 e := by
  intro q n v hv
  rw [add_zero]
  simpa only [A,sub_add_cancel] using sector_act hv (n-1)

theorem Moves.mem (h : Moves W e p x) (vac : W.vacuum ∈ sector W e 0) :
    x ∈ sector W e p := by
  have k := h 0 (-1) _ vac
  rw [zero_add] at k
  change mode (W.Y x) (-1) W.vacuum ∈ _ at k
  rwa [(W.creation x).1] at k

def guards (W : VertexOperatorAlgebra V) (S : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ n v, v ∈ S → Y W x n v ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy n v hv
    rw [Y_add]
    exact S.add_mem (hx n v hv) (hy n v hv)
  smul_mem' := by
    intro c x hx n v hv
    rw [Y_scale]
    exact S.smul_mem c (hx n v hv)

theorem sum_inside {ι : Type*} (S : Submodule ℂ V) (f : ι → V) (h : ∀ i, f i ∈ S) :
    (∑ᶠ i, f i) ∈ S := by
  by_cases fin : (Function.support f).Finite
  · rw [finsum_eq_sum _ fin]
    exact S.sum_mem (fun i _ => h i)
  · rw [finsum_of_infinite_support fin]
    exact S.zero_mem

theorem guards_closed {S : Submodule ℂ V} (hx : x ∈ guards W S) (hy : y ∈ guards W S)
    (n : ℤ) : W.smul x n y ∈ guards W S := by
  intro m v hv
  change W.smul _ _ _ ∈ S
  rw [VertexOperatorAlgebra.mode_iterate]
  refine sum_inside S _ (fun i => ?_)
  exact S.smul_mem _ (S.sub_mem (hx _ _ (hy _ _ hv)) (S.smul_mem _ (hy _ _ (hx _ _ hv))))

theorem Moves.guards (h : Moves W e p x) :
    x ∈ guards W (sector W e 0 ⊔ sector W e 1) := by
  have le (q : ZMod 2) : sector W e q ≤ sector W e 0 ⊔ sector W e 1 := by
    fin_cases q
    · exact le_sup_left
    · exact le_sup_right
  intro n v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem _ (le _ (h _ n a ha)) (le _ (h _ n b hb))

theorem guards_span (vac : W.vacuum ∈ sector W e 0)
    (generate : ∀ S : Submodule ℂ V, (∀ p x, Moves W e p x → x ∈ S) →
      W.vacuum ∈ S → (∀ a ∈ S, ∀ b ∈ S, ∀ n, W.smul a n b ∈ S) → S = ⊤) :
    sector W e 0 ⊔ sector W e 1 = ⊤ := by
  let S := sector W e 0 ⊔ sector W e 1
  have h : guards W S = ⊤ := by
    apply generate
    · exact fun _ _ k => k.guards
    · intro n v hv
      rw [Y_vac]
      split
      · exact hv
      · exact S.zero_mem
    · exact fun _ hx _ hy n => guards_closed hx hy n
  apply eq_top_iff.mpr
  intro x _
  have k : x ∈ guards W S := h.symm ▸ Submodule.mem_top
  have t := k (-1) W.vacuum (show W.vacuum ∈ S from Submodule.mem_sup_left vac)
  change mode (W.Y x) (-1) W.vacuum ∈ S at t
  rwa [(W.creation x).1] at t

variable (C : IsCompl (sector W e 0) (sector W e 1))

def signMap : V →ₗ[ℂ] V :=
  LinearMap.ofIsCompl C (sector W e 0).subtype (-(sector W e 1).subtype)

theorem sign_plus (h : x ∈ sector W e 0) : signMap C x = x :=
  LinearMap.ofIsCompl_apply_left C (φ := (sector W e 0).subtype)
    (ψ := -(sector W e 1).subtype) ⟨x,h⟩

theorem sign_minus (h : x ∈ sector W e 1) : signMap C x = -x :=
  LinearMap.ofIsCompl_apply_right C (φ := (sector W e 0).subtype)
    (ψ := -(sector W e 1).subtype) ⟨x,h⟩

include C in
theorem parts (x : V) :
    ∃ a ∈ sector W e 0, ∃ b ∈ sector W e 1, a+b=x := by
  apply Submodule.mem_sup.mp
  rw [C.sup_eq_top]
  exact Submodule.mem_top

def signEquiv : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofInvolutive (signMap C) (by
    intro x
    obtain ⟨a,ha,b,hb,rfl⟩ := parts C x
    rw [map_add,sign_plus C ha,sign_minus C hb,map_add,map_neg,
      sign_plus C ha,sign_minus C hb,neg_neg])

theorem sign_cov (vac : W.vacuum ∈ sector W e 0) (h : Moves W e p x) :
    Intertwines W (signEquiv C) x := by
  intro n y
  obtain ⟨a,ha,b,hb,rfl⟩ := parts C y
  change signMap C (Y W x n _) = Y W (signMap C x) n (signMap C _)
  rw [map_add,map_add,map_add,sign_plus C ha,sign_minus C hb]
  fin_cases p
  · rw [sign_plus C (h.mem vac), sign_plus C (h 0 n a ha),sign_minus C (h 1 n b hb),
      map_add,map_neg]
  · have k : Y W x n b ∈ sector W e 0 := by
      have u := h 1 n b hb
      exact u
    rw [sign_minus C (h.mem vac), sign_minus C (h 0 n a ha),sign_plus C k,
      show -x = (-1:ℂ) • x by simp,Y_scale,map_add,map_neg]
    module
#print axioms guards_span
#print axioms sign_plus
#print axioms sign_minus
#print axioms sign_cov
end
end MonsterRoute.Ising
