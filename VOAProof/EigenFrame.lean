import FiniteTargets

/-! Choose the first half of a dual frame in cyclic eigenspaces. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem resolution (pos : 0 < N) (x : A) :
    ∑ i ∈ Finset.range N, avg g N (root N ^ i) x = x := by
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have pr := primitive pos
  simp only [avg_val,← Finset.smul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single 0]
  · simp [← Nat.cast_smul_eq_nsmul ℂ,nn,Aut.one_apply]
  · intro j hj ne
    have e := inv_ne_one.mpr (pr.pow_ne_one_of_pos_of_lt ne (Finset.mem_range.mp hj))
    have p (i : ℕ) : ((root N ^ i)^j)⁻¹ = ((root N ^ j)⁻¹)^i := by rw [inv_pow,← pow_mul,mul_comm,pow_mul]
    simp only [p,← Finset.sum_smul]
    rw [geom_sum_eq e,inv_pow,← pow_mul,mul_comm j N,pow_mul,pr.pow_eq_one,one_pow,inv_one,sub_self,zero_div,zero_smul]
  · simp [pos]

def FreeCurrents (g : Aut V) := ∀ x ∈ V.grading 1, g x = x → x = 0

theorem eigenframe (F : Frame V) (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g) :
    ∃ (G : Frame V) (j : Axis → ℕ), ∀ i, 0 < j i ∧ j i < N ∧
      (G.b i).val ∈ g.twistedEigenspace N (j i) := by
  let S := {x : V.grading 1 | ∃ j < N, x.val ∈ g.twistedEigenspace N j}
  have top : Submodule.span ℂ S = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have grade (i : ℕ) : avg g N (root N ^ i) x ∈ V.grading 1 := by
      rw [avg_val]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ ((g^k).map_grading x.property))
    let v (i : ℕ) : V.grading 1 := ⟨_,grade i⟩
    have eq : ∑ i ∈ Finset.range N, v i = x := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact resolution pos x.val
    rw [← eq]
    refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i,Finset.mem_range.mp hi,?_⟩
    rw [← phase_eq]
    exact avg_mem per (pow_ne_zero _ ((primitive pos).ne_zero pos.ne'))
      (by rw [← pow_mul,mul_comm,pow_mul,(primitive pos).pow_eq_one,one_pow]) x.val
  obtain ⟨s,sub,span,li⟩ := exists_linearIndependent ℂ S
  rw [top] at span
  let b : Basis s ℂ (V.grading 1) := Basis.mk li (by simpa using span.ge)
  let e := b.indexEquiv F.b
  let a := b.reindex e
  have spec (i) : a i ∈ S := by
    rw [show a i = (e.symm i).val by rw [show a = b.reindex e from rfl,Basis.reindex_apply]; exact Basis.mk_apply _ _ _]
    exact sub (e.symm i).property
  have := V.finrank 1
  have inj : Function.Injective F.p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    by_contra ne
    obtain ⟨x,hx⟩ := F.separates u ne
    exact hx (by rw [h]; rfl)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := V.grading 1)).symm).mp inj
  choose d hd using fun i => sur (a.coord i)
  have dual (i k) : F.p (a i) (d k) = if i = k then 1 else 0 := by
    rw [F.symm,hd]
    exact a.repr_self_apply i k
  choose j lt ph using (show ∀ i, ∃ j < N, (a i).val ∈ g.twistedEigenspace N j from spec)
  refine ⟨{F with b := a, d := d, dual := dual},j,fun i => ⟨?_,lt i,ph i⟩⟩
  by_contra! h
  have t := ph i
  rw [show j i = 0 by omega,← phase_eq,pow_zero] at t
  exact a.ne_zero i (Subtype.ext (free _ (a i).property (fixed.mp t)))

#print axioms eigenframe
end MonsterRoute.Fractional
