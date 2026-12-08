import ProjectiveFields

/-! Weight, vacuum and conformal data before normalization.
Lower truncation follows from the weight bound. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module
set_option maxHeartbeats 800000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]

structure Conformal (D : Fields G A) where
  grading : ℤ → Submodule ℂ A
  internal : DirectSum.IsInternal grading
  finite : ∀ n, FiniteDimensional ℂ (grading n)
  positive : ∀ n : ℤ, n < 0 → grading n = ⊥
  project : ∀ i d x, x ∈ grading d → D.proj i x ∈ grading d
  weight : ∀ {a b} x, x ∈ grading a → ∀ y, y ∈ grading b → ∀ m,
    mode (D.Y x) m y ∈ grading (a+b-m-1)
  vac : A
  vac_mem : vac ∈ grading 0
  vac_zero : D.proj 0 vac = vac
  vac_grade : grading 0 = ℂ ∙ vac
  unit : D.Y vac = 1
  create : ∀ x, mode (D.Y x) (-1) vac = x ∧ ∀ n : ℤ, 0 ≤ n → mode (D.Y x) n vac = 0
  ω : A
  stress_mem : ω ∈ grading 2
  stress_zero : D.proj 0 ω = ω
  charge : ℂ
  vir : ∀ m n : ℤ, ⁅mode (D.Y ω) (m+1),mode (D.Y ω) (n+1)⁆ =
    ((m:ℂ)-n) • mode (D.Y ω) (m+n+1) +
    (if m+n = 0 then (((m:ℂ)^3-m)/12 * charge) • (1 : End ℂ A) else 0)
  energy : ∀ {n : ℤ} x, x ∈ grading n → mode (D.Y ω) 1 x = (n:ℂ) • x
  translate : ∀ x, D.Y (mode (D.Y ω) 0 x) = deriv (D.Y x)

namespace Conformal
variable {D : Fields G A} (C : Conformal D) (S : D.P.Solution)

theorem graded {a b} (x : A) (hx : x ∈ C.grading a) (y : A) (hy : y ∈ C.grading b) (m : ℤ) :
    mode (D.corrected S x) m y ∈ C.grading (a+b-m-1) := by
  change (∑ i, D.Y (D.proj i x) (-m-1) * D.diag S i) y ∈ _
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => C.weight _ (C.project i a x hx) _ ?_ m
  rw [D.diag_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (C.project j b y hy)

private theorem all_states (p : A → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (grade : ∀ d x, x ∈ C.grading d → p x) (x : A) : p x := by
  have m : x ∈ ⨆ d, C.grading d := by rw [C.internal.submodule_iSup_eq_top]; trivial
  exact Submodule.iSup_induction C.grading (motive := p) m grade zero add

include C in
theorem truncated (x y : A) : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode (D.corrected S x) n y = 0 := by
  unfold mode
  refine C.all_states (fun t => ∃ N : ℤ, ∀ n : ℤ, N ≤ n → D.corrected S t (-n-1) y = 0)
    ⟨0,fun n _ => by rw [map_zero]; rfl⟩ ?_ ?_ x
  · rintro a b ⟨l,hl⟩ ⟨r,hr⟩
    refine ⟨max l r,fun n hn => ?_⟩
    rw [map_add]
    exact (congrArg₂ (· + ·) (hl n ((le_max_left _ _).trans hn))
      (hr n ((le_max_right _ _).trans hn))).trans (add_zero _)
  intro a t ht
  refine C.all_states (fun z => ∃ N : ℤ, ∀ n : ℤ, N ≤ n → D.corrected S t (-n-1) z = 0)
    ⟨0,fun n _ => map_zero _⟩ ?_ ?_ y
  · rintro b c ⟨l,hl⟩ ⟨r,hr⟩
    exact ⟨max l r,fun n hn => by rw [map_add,hl n ((le_max_left _ _).trans hn),
      hr n ((le_max_right _ _).trans hn),add_zero]⟩
  intro b z hz
  refine ⟨a+b,fun n hn => ?_⟩
  have t := C.graded S t ht z hz n
  rwa [C.positive _ (by omega),Submodule.mem_bot] at t

end Conformal
#print axioms Conformal.truncated
end MonsterRoute.Gluing
