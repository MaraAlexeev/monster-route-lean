import ThreeForms
import Mathlib.LinearAlgebra.Span.Basic

/-! The three tensor identities need only be checked on the original
test columns. Pass to their joint span before selecting point probes. -/
noncomputable section
namespace MonsterRoute.Three
open Finset
variable {D I : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]

abbrev Columns (f g : I → D → ℂ) :=
  Submodule.span ℂ (Set.range (fun i => (f i,g i)))

variable {f g : I → D → ℂ}

omit [AddCommGroup D] [Fintype D] [DecidableEq D] in
private theorem slot {K : Type} [Fintype K] (q : K → D) (a b : K → ℂ)
    (h : ∀ i, ∑ k, f i (q k) * a k = ∑ k, g i (q k) * b k)
    (x : Columns f g) :
    ∑ k, x.val.1 (q k) * a k = ∑ k, x.val.2 (q k) * b k := by
  obtain ⟨x,hx⟩ := x
  change ∑ k, x.1 (q k) * a k = ∑ k, x.2 (q k) * b k
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => simp
  | add x y _ _ ix iy => simp [add_mul,sum_add_distrib,ix,iy]
  | smul c x _ ix => simp [mul_assoc,← mul_sum,ix]

omit [AddCommGroup D] [Fintype D] [DecidableEq D] in
private theorem triple {K : Type} [Fintype K] (a b c : K → D)
    (h : ∀ i j l, ∑ k, f i (a k) * f j (b k) * f l (c k) =
      ∑ k, g i (a k) * g j (b k) * g l (c k)) (x y z : Columns f g) :
    ∑ k, x.val.1 (a k) * y.val.1 (b k) * z.val.1 (c k) =
      ∑ k, x.val.2 (a k) * y.val.2 (b k) * z.val.2 (c k) := by
  simp_rw [mul_assoc]
  refine slot a (fun k => y.val.1 (b k) * z.val.1 (c k))
    (fun k => y.val.2 (b k) * z.val.2 (c k)) ?_ x
  intro i
  simp_rw [mul_left_comm (f i _),mul_left_comm (g i _)]
  refine slot b (fun k => f i (a k) * z.val.1 (c k))
    (fun k => g i (a k) * z.val.2 (c k)) ?_ y
  intro j
  simp_rw [← mul_assoc, mul_comm _ (z.val.1 _), mul_comm _ (z.val.2 _)]
  refine slot c (fun k => f j (b k) * f i (a k))
    (fun k => g j (b k) * g i (a k)) ?_ z
  intro l
  simpa only [mul_comm, mul_assoc, mul_left_comm] using h i j l

theorem span_tests
    (left : ∀ i, ∃ x : Columns f g, x.val.1 = delta i)
    (right : ∀ i, ∃ x : Columns f g, x.val.2 = delta i)
    (two : ∀ v w, pair (f v) (f w) = pair (g v) (g w))
    (same : ∀ v w t, point (f v) (f w) (f t) = point (g v) (g w) (g t))
    (add : ∀ v w t, graph (f v) (f w) (f t) = graph (g v) (g w) (g t)) :
    ∃ σ : D ≃+ D, ∀ v x, g v x = f v (σ x) := by
  have tests : Tests (fun x : Columns f g => x.val.1) (fun x => x.val.2) := by
    refine ⟨left,right,?_,triple id id id same,?_⟩
    · intro x y
      exact slot id y.val.1 y.val.2 (fun i => by
        simp_rw [mul_comm (f i _),mul_comm (g i _)]
        exact slot id (f i) (g i) (fun j => two j i) y) x
    · intro x y z
      simp only [graph, ← Fintype.sum_prod_type'] at add ⊢
      exact triple Prod.fst Prod.snd (fun k => k.1+k.2) add x y z
  obtain ⟨σ,e⟩ := tests.linear
  exact ⟨σ,fun i => e ⟨(f i,g i),Submodule.subset_span ⟨i,rfl⟩⟩⟩

#print axioms span_tests
end MonsterRoute.Three
