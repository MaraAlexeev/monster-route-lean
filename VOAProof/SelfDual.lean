import Dual

namespace MonsterRoute.Neighbour
open VOA
open scoped TensorProduct

/-- An integral inverse to the Gram pairing implies equality with the real dual. -/
theorem real_duality (L : VOA.IntegralLattice.{0})
    (rep : ∀ f : L.carrier →ₗ[ℤ] ℤ, ∃ w, ∀ v, L.form w v = f v) : L.SelfDual := by
  classical
  let b := Module.Free.chooseBasis ℤ L.carrier
  choose d hd using fun i => rep (b.coord i)
  have readReal (i) (x : ℝ ⊗[ℤ] L.carrier) :
      (b.baseChange ℝ).repr x i = L.formℝ x (L.toReal (d i)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | tmul a v =>
      rw [Module.Basis.baseChange_repr_tmul]
      change _ = L.form.baseChange ℝ (a ⊗ₜ[ℤ] v) ((1:ℝ) ⊗ₜ[ℤ] d i)
      rw [LinearMap.BilinForm.baseChange_tmul,L.isSymm.eq v (d i),hd,mul_one]
      rfl
  intro x
  constructor
  · intro hx
    choose k hk using fun i => hx (d i)
    let y := ∑ i, k i • b i
    refine ⟨y,(b.baseChange ℝ).repr.injective ?_⟩
    ext i
    change (b.baseChange ℝ).repr ((1:ℝ) ⊗ₜ[ℤ] y) i = _
    rw [Module.Basis.baseChange_repr_tmul,readReal,hk]
    simp [y,zsmul_eq_mul,Finsupp.single_apply]
  · rintro ⟨v,rfl⟩
    exact L.le_dual v

theorem selfDual : lattice.SelfDual := real_duality lattice perfect

theorem leech_properties :
    lattice.rank = 24 ∧ lattice.PosDef ∧ lattice.Even ∧ lattice.SelfDual ∧
    ∀ v : lattice.carrier, lattice.form v v ≠ 2 :=
  ⟨rank,pos,even,selfDual,no_roots⟩

#print axioms selfDual
#print axioms leech_properties
end MonsterRoute.Neighbour
