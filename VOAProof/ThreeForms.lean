import SplitFourier
import Mathlib.Tactic.ByContra

/-! The three tensor identities recognize the additive label group.
Test columns may already include linear combinations. -/
noncomputable section
namespace MonsterRoute.Three
open Finset
variable {D I : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]

def delta (i x : D) : ℂ := if x = i then 1 else 0

def pair (a b : D → ℂ) := ∑ x, a x * b x
def point (a b c : D → ℂ) := ∑ x, a x * b x * c x
def graph (a b c : D → ℂ) := ∑ x, ∑ y, a x * b y * c (x+y)

structure Tests (f g : I → D → ℂ) : Prop where
  left : ∀ i, ∃ v, f v = delta i
  right : ∀ i, ∃ v, g v = delta i
  two : ∀ v w, pair (f v) (f w) = pair (g v) (g w)
  same : ∀ v w t, point (f v) (f w) (f t) = point (g v) (g w) (g t)
  add : ∀ v w t, graph (f v) (f w) (f t) = graph (g v) (g w) (g t)

omit [AddCommGroup D] in
theorem detects {f g : I → D → ℂ}
    (left : ∀ i, ∃ v, f v = delta i) (right : ∀ i, ∃ v, g v = delta i)
    (two : ∀ v w, pair (f v) (f w) = pair (g v) (g w))
    (same : ∀ v w t, point (f v) (f w) (f t) = point (g v) (g w) (g t))
    (x : D) : ∃ i, ∀ v, g v x = f v i := by
  obtain ⟨w,hw⟩ := right x
  have nz : ∃ i, f w i ≠ 0 := by
    by_contra! zero
    have e := two w w
    simp [pair,hw,delta,zero] at e
  obtain ⟨i,hi⟩ := nz
  obtain ⟨t,ht⟩ := left i
  have e := two t w
  simp [pair,ht,hw,delta] at e
  refine ⟨i,fun v => ?_⟩
  have a := same t v w
  simp [point,ht,hw,delta] at a
  apply mul_left_cancel₀ hi
  rw [mul_comm (f w i) (f v i)]
  exact (by simpa only [← e] using a.symm)

variable {f g : I → D → ℂ}

theorem Tests.perm (h : Tests f g) : ∃ σ : D ≃ D, ∀ v x, g v x = f v (σ x) := by
  choose s e using detects h.left h.right h.two h.same
  have inj : Function.Injective s := by
    intro x y eq
    obtain ⟨v,hv⟩ := h.right y
    have a : g v x = g v y := by rw [e,e,eq]
    by_contra ne
    simp [hv,delta,ne] at a
  exact ⟨Equiv.ofBijective s ((Finite.injective_iff_bijective).mp inj),fun v x => e x v⟩

theorem graph_delta (i j : D) (c : D → ℂ) :
    graph (delta i) (delta j) c = c (i+j) := by
  unfold graph
  rw [sum_eq_single i]
  · simp [delta]
  · intro x _ ne
    simp [delta,ne]
  · simp

theorem Tests.linear (h : Tests f g) : ∃ σ : D ≃+ D, ∀ v x, g v x = f v (σ x) := by
  obtain ⟨s,e⟩ := h.perm
  have add (x y : D) : s (x+y) = s x + s y := by
    obtain ⟨u,hu⟩ := h.left (s x)
    obtain ⟨v,hv⟩ := h.left (s y)
    obtain ⟨w,hw⟩ := h.left (s x + s y)
    have a := h.add u v w
    have gu : g u = delta x := funext fun z => by simp [e,hu,delta]
    have gv : g v = delta y := funext fun z => by simp [e,hv,delta]
    rw [hu,hv,gu,gv,graph_delta,graph_delta,e,hw] at a
    by_contra ne
    simp [delta,ne] at a
  exact ⟨⟨s,add⟩,e⟩

#print axioms Tests.linear
end MonsterRoute.Three
