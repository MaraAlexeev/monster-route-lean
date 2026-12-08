import PrimitiveMatch
import VOA.Core.QuasiPrimaryDecomp

/-! Quasi-primary induction inside a prescribed eigenspace. Averaging the
two summands separately keeps both the degree and the charge visible. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} {a : ℂ}

theorem avg_virasoro (g : Aut V) (n : ℕ) (a : ℂ) (m : ℤ) (x : A) :
    avg g n a (V.L m x) = V.L m (avg g n a x) := by
  have h (f : Aut V) : f (V.L m x) = V.L m (f x) := by
    change f (V.smul V.conformalVector (m+1) x) = V.smul V.conformalVector (m+1) (f x)
    rw [f.map_smul',f.map_omega]
  simp only [avg_val,map_sum,map_smul,h]

theorem phase_induction (pos : 0 < n) (per : g^n = 1) (na : a ≠ 0) (ra : a^n = 1)
    (one : ∀ v, v ∈ V.grading 1 → V.L 1 v = 0)
    {D : ℤ → A → Prop}
    (base : ∀ p x, x ∈ V.grading p → x ∈ part g a → V.L 1 x = 0 → D p x)
    (step : ∀ p x t, x ∈ V.grading p → x ∈ part g a → V.L 1 x = 0 →
      t ∈ V.grading (p-1) → t ∈ part g a → D (p-1) t → D p (x + V.L (-1) t))
    (p : ℤ) (x : A) (hx : x ∈ V.grading p) (ax : x ∈ part g a) : D p x := by
  by_cases hp : p ≤ 0
  · exact base p x hx ax (L1_eq_zero_le0 V hp hx)
  obtain ⟨u,t,hu,qu,ht,eq⟩ := qpDecomp V one (by omega : 1 ≤ p) hx
  have hs := avg_self pos na ax
  rw [eq,map_add,avg_virasoro] at hs
  rw [eq,← hs]
  exact step _ _ _ (avg_grade hu _ _ _) (avg_mem per na ra _)
    (by rw [← avg_virasoro,qu,map_zero]) (avg_grade ht _ _ _) (avg_mem per na ra _)
    (phase_induction pos per na ra one base step _ _ (avg_grade ht _ _ _) (avg_mem per na ra _))
termination_by p.toNat
decreasing_by omega

#print axioms phase_induction
end MonsterRoute.Products
end
