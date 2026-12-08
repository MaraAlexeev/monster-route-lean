import ModuleVacuum

/-! The parity obstruction in Miyamoto's cyclic orbifold argument,
specialized to involutions. Clearing one shifted factorial turns the
sequences from skew symmetry into polynomials. -/
noncomputable section
namespace MonsterRoute.Parity
open Polynomial VOA

def Regular (f : ℕ → ℂ) : Prop :=
  ∃ k : ℕ, ∃ p : ℂ[X], ∀ n : ℕ, ((n+k).factorial : ℂ) * f n = p.eval (n : ℂ)

namespace Regular
variable {f g : ℕ → ℂ}

theorem raise (h : Regular f) :
    ∃ k, ∀ l : ℕ, k ≤ l → ∃ p : ℂ[X], ∀ n : ℕ, ((n+l).factorial : ℂ) * f n = p.eval (n : ℂ) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun l le => ?_⟩
  induction l,le using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨(X+C (l+1:ℂ))*p,fun n => ?_⟩
    rw [← Nat.add_assoc,Nat.factorial_succ,eval_mul,eval_add,eval_X,eval_C,← hp]
    push_cast
    ring

theorem add (h : Regular f) (t : Regular g) : Regular (fun n => f n + g n) := by
  obtain ⟨k,a⟩ := h.raise
  obtain ⟨l,b⟩ := t.raise
  obtain ⟨p,hp⟩ := a (max k l) (le_max_left _ _)
  obtain ⟨q,hq⟩ := b (max k l) (le_max_right _ _)
  exact ⟨max k l,p+q,fun n => by rw [mul_add,hp,hq,eval_add]⟩

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (h : ∀ i ∈ s, Regular (f i)) :
    Regular (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i s ne ih =>
    simp only [Finset.sum_insert ne]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem divided (l : ℕ) (z : ℂ) : Regular (fun n => ((n+l).factorial : ℂ)⁻¹ * z) := by
  refine ⟨l,C z,fun n => ?_⟩
  have nz : ((n+l).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul,eval_C]

theorem binomial (h : Regular f) (j : ℕ) :
    Regular (fun n => (negOnePow j * cbz (-(n:ℤ)-2) j) * f n) := by
  obtain ⟨k,p,hp⟩ := h
  refine ⟨k,C (negOnePow j) * ((∏ i ∈ Finset.range j, (-X-C 2-C (i:ℂ))) *
    C ((j.factorial : ℂ)⁻¹)) * p,fun n => ?_⟩
  dsimp only
  rw [cbz_apply_nonneg _ (by omega),Int.toNat_natCast,gBinom]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_neg,eval_X,← hp,Int.cast_sub,
    Int.cast_neg,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem alternating {z : ℂ} (l : ℕ)
    (h : Regular (fun n => negOnePow (-(n:ℤ)-2) * (((n+l).factorial : ℂ)⁻¹ * z))) :
    z = 0 := by
  obtain ⟨k,a⟩ := h.raise
  obtain ⟨m,b⟩ := (divided l z).raise
  obtain ⟨p,hp⟩ := a (max k m) (le_max_left _ _)
  obtain ⟨q,hq⟩ := b (max k m) (le_max_right _ _)
  have e (n : ℕ) : p.eval (n : ℂ) = negOnePow (-(n:ℤ)-2) * q.eval (n : ℂ) := by
    rw [← hp,← hq]; ring
  have eq : p = q := by
    apply eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => ((2*n : ℕ) : ℂ)) := by
      intro x y he
      dsimp only at he
      have : 2*x = 2*y := by exact_mod_cast he
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    rw [Set.mem_ofPred_eq,e,negOnePow,ite_eq_left ⟨-(n:ℤ)-1,by push_cast; ring⟩,one_mul]
  have t := e 1
  rw [eq,show negOnePow (-((1:ℕ):ℤ)-2) = -1 by rw [negOnePow,ite_eq_right (by rintro ⟨k,hk⟩; omega)]] at t
  have t' : q.eval ((1:ℕ):ℂ) = 0 := by linear_combination t / 2
  rw [← hq] at t'
  have nz (i : ℕ) : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  exact (mul_eq_zero.mp ((mul_eq_zero.mp t').resolve_left (nz _))).resolve_left (inv_ne_zero (nz _))
end Regular
#print axioms Regular.alternating
end MonsterRoute.Parity
