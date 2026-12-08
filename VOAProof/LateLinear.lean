import LateOrder

/-! Extend ordered tests by finite sums. No common cutoff for all
weights is assumed. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra Module
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}
    {a : ℕ} {u v w : A} {x y : M}

theorem Late.left (h : Late n V Y f a u v x) (cut : Column.Trunc Y) (p : Late n V Y f a w v x) :
    Late n V Y f a (u+w) v x :=
  h.add cut p (by intros;simp) (by intros;simp [PreVertexAlgebra.smul_add_left])

theorem Late.right (h : Late n V Y f a u v x) (cut : Column.Trunc Y) (p : Late n V Y f a u w x) :
    Late n V Y f a u (v+w) x :=
  h.add cut p (by intros;simp) (by intros;simp [PreVertexAlgebra.smul_add_right])

theorem Late.source (h : Late n V Y f a u v x) (cut : Column.Trunc Y) (p : Late n V Y f a u v y) :
    Late n V Y f a u v (x+y) :=
  h.add cut p (by intros;simp) (by intros;simp)

omit [NeZero n] in
theorem zero_left : Late n V Y f a 0 v x := by
  exact ⟨0,fun _ _ _ _ _ => by simp [P,I,Jet.J,PreVertexAlgebra.smul_zero_left]⟩

omit [NeZero n] in
theorem zero_source : Late n V Y f a u v 0 := by
  exact ⟨0,fun _ _ _ _ _ => by simp [P,I,Jet.J]⟩

#print axioms Late.source
end MonsterRoute.Fractional.Residue
end
