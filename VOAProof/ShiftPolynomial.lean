import ShiftIterate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Vector-valued polynomial identities can be tested at the multiples
of thirty. No dimension bound on the vector space is needed. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3


inductive Poly {M : Type} [AddCommGroup M] [Module ℂ M] : (ℕ → M) → Prop where
  | const (x : M) : Poly (fun _ => x)
  | add {f g} : Poly f → Poly g → Poly (fun j => f j + g j)
  | times {f} : Poly f → Poly (fun j => (j:ℂ) • f j)

namespace Poly
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem map {f : ℕ → M} (h : Poly f) (L : M →ₗ[ℂ] N) : Poly (fun j => L (f j)) := by
  induction h with
  | const => exact const _
  | add _ _ a b => simp only [map_add]; exact add a b
  | times _ a => simp only [map_smul]; exact times a

theorem scale (c : ℂ) {f : ℕ → M} (h : Poly f) : Poly (fun j => c • f j) :=
  h.map (c • (LinearMap.id : End ℂ M))

theorem sub {f g : ℕ → M} (h : Poly f) (k : Poly g) : Poly (fun j => f j - g j) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using add h (scale (-1) k)

theorem smul {c : ℕ → ℂ} {f : ℕ → M} (hc : Poly c) (hf : Poly f) :
    Poly (fun j => c j • f j) := by
  induction hc with
  | const => exact scale _ hf
  | add _ _ a b => simp only [add_smul]; exact add a b
  | times _ a => simp only [smul_eq_mul,mul_smul]; exact times a

theorem apply {f : ℕ → M →ₗ[ℂ] N} {g : ℕ → M} (hf : Poly f) (hg : Poly g) :
    Poly (fun j => f j (g j)) := by
  induction hf with
  | const L => exact hg.map L
  | add _ _ a b => exact add a b
  | times _ a => exact times a

theorem sum {I : Type} (s : Finset I) (f : I → ℕ → M) (h : ∀ i ∈ s, Poly (f i)) :
    Poly (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ne ih =>
    simp only [Finset.sum_insert ne]
    exact add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

open Polynomial in
theorem scalar {f : ℕ → ℂ} (h : Poly f) : ∃ p : ℂ[X], ∀ j : ℕ, f j = p.eval (j:ℂ) := by
  induction h with
  | const c => exact ⟨C c,fun _ => by simp⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q,fun j => by simp only [hp,hq,eval_add]⟩
  | times _ a =>
    obtain ⟨p,hp⟩ := a
    exact ⟨X*p,fun j => by simp only [hp,eval_mul,eval_X,smul_eq_mul]⟩

theorem interpolate {f g : ℕ → M} (hf : Poly f) (hg : Poly g)
    (e : ∀ s, f (30*s) = g (30*s)) (j : ℕ) : f j = g j := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  obtain ⟨p,hp⟩ := scalar ((hf.sub hg).map φ)
  have z : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun s : ℕ => ((30*s:ℕ):ℂ)) := by
      intro a b h
      have t : 30*a = 30*b := Nat.cast_injective (R := ℂ) h
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨s,rfl⟩
    change p.eval _ = Polynomial.eval _ 0
    rw [← hp,e,sub_self,map_zero,Polynomial.eval_zero]
  rw [hp,z,Polynomial.eval_zero]

theorem variable_poly : Poly (fun j : ℕ => (j:ℂ)) := by
  simpa using times (const (1:ℂ))

theorem binom {f : ℕ → ℂ} (h : Poly f) (n : ℕ) :
    Poly (fun j => cbinom (f j) n) := by
  have prod (k : ℕ) : Poly (fun j => ∏ i ∈ Finset.range k, (f j - (i:ℂ))) := by
    induction k with
    | zero => simp only [Finset.range_zero,Finset.prod_empty]; exact const _
    | succ k ih =>
      simp only [Finset.prod_range_succ]
      exact smul ih (h.sub (const _))
  simp only [cbinom,div_eq_inv_mul]
  exact scale _ (prod n)
end Poly

theorem coeff_poly (n : ℕ) : Poly (fun j => coeff j n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [coeff]; exact Poly.const _
    | succ n =>
      simp only [coeff]
      apply Poly.scale
      refine Poly.sum (Finset.univ : Finset (Fin (n+1))) (fun l j => ((-1:ℂ)^(n+2-l.val) * (j:ℂ)/30) •
        (mode ((V).Y H) ((n+1:ℕ) - (l.val:ℤ)) ∘ₗ coeff j l.val)) ?_
      intro l _
      refine Poly.smul (c := fun j : ℕ => (-1:ℂ)^(n+2-l.val) * (j:ℂ)/30) (f := fun j => mode ((V).Y H) ((n+1:ℕ) - (l.val:ℤ)) ∘ₗ coeff j l.val) ?_ ?_
      · simp only [div_eq_mul_inv,mul_right_comm _ (_:ℂ) (30:ℂ)⁻¹]
        exact Poly.scale _ Poly.variable_poly
      · let A := mode ((V).Y H) ((n+1:ℕ) - (l.val:ℤ))
        let L : End ℂ (End ℂ FockSpace) :=
          { toFun := fun B => A ∘ₗ B
            map_add' := fun _ _ => LinearMap.comp_add _ _ _
            map_smul' := fun _ _ => by ext; simp }
        exact Poly.map (N := End ℂ FockSpace) (ih l.val l.isLt) L

#print axioms Poly.interpolate
#print axioms coeff_poly
end MonsterRoute.Neighbour.Li
