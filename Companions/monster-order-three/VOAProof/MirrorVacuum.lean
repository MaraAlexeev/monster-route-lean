import MirrorExtension

/-! A simple extension with a direct tensor vacuum summand is
self-dual if the two factors are. Pull the two vacuum functionals
back along the projection. Their product annihilates total L₁ and
detects the vacuum. No regularity of the extension is required. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module TensorProduct
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] {V : VertexOperatorAlgebra A}
    {W : VertexOperatorAlgebra B} {E : VertexOperatorAlgebra C}

theorem vacuum_test (dual : V.SelfDual) (nz : V.vacuum ≠ 0) :
    ∃ f : A →ₗ[ℂ] ℂ, f V.vacuum ≠ 0 ∧ ∀ x, f (V.smul V.conformalVector 2 x) = 0 := by
  obtain ⟨P,_,rad⟩ := dual
  refine ⟨P.form V.vacuum,form_vacuum_ne_zero_of_leftRadical_eq_bot nz rad,fun x => ?_⟩
  have e := P.virasoro_adj (-1) V.vacuum x
  have z : V.L (-1) V.vacuum = 0 := V.smul_vacuum_nonneg _ (by norm_num : (0:ℤ) ≤ 0)
  rw [z,map_zero,LinearMap.zero_apply,neg_neg] at e
  exact e.symm

theorem dual_of_test (simple : E.IsSimple) (f : C →ₗ[ℂ] ℂ) (vac : f E.vacuum ≠ 0)
    (zero : ∀ x, f (E.smul E.conformalVector 2 x) = 0) : E.SelfDual := by
  apply (selfDual_iff simple).mpr
  intro x hx
  have m : E.smul E.conformalVector 2 x ∈ E.grading 0 :=
    E.smul_mem_grading E.conformalVector_mem_grading_two hx 2
  rw [E.vacuum_grade,Submodule.mem_span_singleton] at m
  obtain ⟨a,e⟩ := m
  have h := zero x
  rw [← e,map_smul] at h
  change E.smul E.conformalVector 2 x = 0
  rw [← e,(smul_eq_zero.mp h).resolve_right vac,zero_smul]

variable {n : ℕ} [NeZero n]
    {F : ZMod n → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (D : Packet F C)

omit [NeZero n] in
theorem Packet.by_tensor (P : C → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ j u v, P (D.inc j (u ⊗ₜ[ℂ] v))) (x : C) : P x := by
  have m : x ∈ ⨆ j, LinearMap.range (D.inc j) := by rw [D.total];trivial
  refine Submodule.iSup_induction _ (motive := P) m ?_ zero add
  rintro j _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul u v => exact one j u v
  | add _ _ a b => rw [map_add];exact add _ _ a b

end MonsterRoute.Reflection.Single
end
