import ThreeSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Only the original columns have to separate labels. Preservation
of their bilinear form forces the transformed columns to span too. -/
noncomputable section
namespace MonsterRoute.Three
open Finset
variable {D I : Type} [Fintype D] [DecidableEq D] {f g : I → D → ℂ}

omit [DecidableEq D] in
theorem paired (h : ∀ v w, pair (f v) (f w) = pair (g v) (g w))
    (x y : Columns f g) : pair x.val.1 y.val.1 = pair x.val.2 y.val.2 := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  change pair x.1 y.1 = pair x.2 y.2
  unfold pair
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    induction hy using Submodule.span_induction with
    | mem w hw => obtain ⟨j,rfl⟩ := hw; exact h i j
    | zero => simp
    | add a b _ _ ia ib => simp [mul_add,sum_add_distrib,ia,ib]
    | smul c a _ ia =>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
        mul_left_comm (f i _),mul_left_comm (g i _),← mul_sum,ia]
  | zero => simp
  | add a b _ _ ia ib => simp [add_mul,sum_add_distrib,ia,ib]
  | smul c a _ ia => simp [mul_assoc,← mul_sum,ia]

theorem probes (left : ∀ i, ∃ x : Columns f g, x.val.1 = delta i)
    (two : ∀ v w, pair (f v) (f w) = pair (g v) (g w)) :
    ∀ i, ∃ x : Columns f g, x.val.2 = delta i := by
  classical
  choose v hv using left
  let s : (D → ℂ) →ₗ[ℂ] Columns f g :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  have first (x : D → ℂ) : (s x).val.1 = x := by
    funext j
    simp [s,LinearMap.sum_apply,Prod.fst_sum,Finset.sum_apply,hv,delta]
  let t : (D → ℂ) →ₗ[ℂ] (D → ℂ) :=
    (LinearMap.snd ℂ _ _).comp ((Columns f g).subtype.comp s)
  have inj : Function.Injective t := by
    intro x y eq
    change (s x).val.2 = (s y).val.2 at eq
    funext i
    have e := (paired two (s x) (v i)).trans
      ((congrArg (fun u => pair u (v i).val.2) eq).trans (paired two (s y) (v i)).symm)
    simpa [pair,first,hv,delta] using e
  intro i
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj (delta i)
  exact ⟨s x,hx⟩

omit [Fintype D] in
theorem separate (left : ∀ i, ∃ x : Columns f g, x.val.1 = delta i)
    (a b : D) (eq : ∀ v, f v a = f v b) : a = b := by
  obtain ⟨⟨x,hx⟩,e⟩ := left a
  change x.1 = delta a at e
  have same : x.1 a = x.1 b := by
    clear e
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨v,rfl⟩ := hy; exact eq v
    | zero => rfl
    | add x y _ _ ix iy => simp [ix,iy]
    | smul c x _ ix => simp [ix]
  by_contra ne
  simp [e,delta,Ne.symm ne] at same

#print axioms probes
#print axioms separate
end MonsterRoute.Three
