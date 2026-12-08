import FormalRows

/-! A finite rank test at a second cusp. The rescaling may vary with
temperature and need not be invertible. Only the scalar entries of
the relations need converge at positive temperature. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open Module
variable {E ι : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (L : E →ₗ[ℂ] Series) (q : ℝ → ℂ) (R : ℝ → End ℂ E)

def limits : Submodule ℂ E where
  carrier := {v | ∃ f : ℝ → E, (∀ᶠ x in 𝓝[>] (0:ℝ), f x ∈ rows b L (q x)) ∧
    ∀ i, Tendsto (fun x => b.repr (R x (f x)) i) (𝓝[>] 0) (𝓝 (b.repr v i))}
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ => Submodule.zero_mem _,
    fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨f,hf,a⟩ ⟨g,hg,c⟩
    refine ⟨fun x => f x + g x,?_,fun i => by simpa using (a i).add (c i)⟩
    filter_upwards [hf,hg] with x h k
    exact Submodule.add_mem _ h k
  smul_mem' := by
    rintro z u ⟨f,hf,a⟩
    refine ⟨fun x => z • f x,?_,fun i => by simpa using (a i).const_mul z⟩
    filter_upwards [hf] with x h
    exact Submodule.smul_mem _ _ h

theorem limits_proper (ne : L ≠ 0) : limits b L q R ≠ ⊤ := by
  intro top
  have all (j) : ∃ f : ℝ → E, (∀ᶠ x in 𝓝[>] (0:ℝ), f x ∈ rows b L (q x)) ∧
      ∀ i, Tendsto (fun x => b.repr (R x (f x)) i) (𝓝[>] 0) (𝓝 (b.repr (b j) i)) :=
    show b j ∈ limits b L q R by rw [top]; trivial
  choose f good conv using all
  let v := fun (x : ℝ) (j : ι) => f j x
  have zero : ∀ᶠ x in 𝓝[>] (0:ℝ), b.det (R x ∘ v x) = 0 := by
    filter_upwards [eventually_all.mpr good] with x hx
    rw [b.det_comp,dependent b L (q x) ne (v x) hx,mul_zero]
  have t : Tendsto (fun x => b.det (R x ∘ v x)) (𝓝[>] 0) (𝓝 (b.det b)) := by
    simp only [Basis.det_apply,Matrix.det_apply']
    apply tendsto_finsetSum
    intro σ _
    apply Tendsto.const_mul
    apply tendsto_finsetProd
    intro j _
    exact conv j (σ j)
  rw [b.det_self] at t
  exact one_ne_zero (tendsto_nhds_unique t (tendsto_const_nhds.congr' (zero.mono (fun _ e => e.symm))))

#print axioms limits_proper
end MonsterRoute.Heat
