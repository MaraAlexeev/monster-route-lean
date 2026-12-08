import TurnTest
import OppositePhase

/-! The complete set of weights is a translate of an additive monoid.
No Fock space model or prior assumption on the spacing is needed. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (F : Frame V) (r : Axis → ℕ)
  (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i))

theorem lower_or_highest {y : M} :
    Highest T y ∨ ∃ i k, 0 < k ∧ T.YM (F.b i) k y ≠ 0 := by
  by_cases h : ∃ i k, 0 < k ∧ T.YM (F.b i) k y ≠ 0
  · exact Or.inr h
  push Not at h
  left
  intro u hu k hk
  let f : V.grading 1 →ₗ[ℂ] M :=
    { toFun := fun v => T.YM v.val k y
      map_add' := by intro v w; simp
      map_smul' := by intro c v; simp }
  exact F.on_basis f (fun i => h i k hk) ⟨u,hu⟩

include ph in
theorem spectrum (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    {a : ℕ} (low : Bottom T ((a:ℂ)/N)) (live : T.weight ((a:ℂ)/N) ≠ ⊥)
    (w : ℂ) :
    T.weight w ≠ ⊥ ↔ ∃ l : List Axis, w = ((a+(l.map r).sum:ℕ):ℂ)/N := by
  constructor
  · have p : (0:ℝ) < N := by exact_mod_cast pos
    obtain ⟨m,hm⟩ := exists_nat_gt ((w.re-((a:ℂ)/N).re)*N)
    induction m generalizing w with
    | zero =>
      intro occ
      have := mul_nonneg (sub_nonneg.mpr (low w occ)) p.le
      rw [Nat.cast_zero] at hm
      linarith
    | succ m ih =>
      intro occ
      obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
      rcases lower_or_highest T F (y := y) with h|⟨i,k,hk,nz⟩
      · refine ⟨[],?_⟩
        simpa using (highest_energy T F pos sr hol c r ph hy ne h).trans
          (energy_formula T F pos per sr hol c r ph low live).symm
      have modulo : (k+r i)%(N:ℤ) = 0 := by
        by_contra e
        exact nz (by rw [T.support _ _ (ph i).2.2 _ e]; rfl)
      obtain ⟨s,hs⟩ := lowering_sum F r ph pos i k hk modulo
      have t := shifts T pos per (F.b i).property hy k
      rw [show w+((1:ℤ):ℂ)-(k:ℂ)/N-1 = w-k/N by push_cast; ring] at t
      have ht : ((w-(k:ℂ)/N).re-((a:ℂ)/N).re)*N < m := by
        rw [show (k:ℂ)/N = ((k:ℝ)/N : ℝ) by push_cast; rfl,Complex.sub_re,Complex.ofReal_re]
        have u : (1:ℝ) ≤ k := by exact_mod_cast hk
        have v := div_mul_cancel₀ (k:ℝ) p.ne'
        rw [Nat.cast_succ] at hm
        linarith
      obtain ⟨l,hl⟩ := ih _ ht (fun e => nz (by rwa [e,Submodule.mem_bot] at t))
      refine ⟨s++l,?_⟩
      rw [List.map_append,List.sum_append,sub_eq_iff_eq_add.mp hl,← hs]
      simp only [Nat.cast_add,Int.cast_natCast]
      ring
  · rintro ⟨l,rfl⟩
    exact raised_list T pos per F r ph low live l

include ph in
theorem gap_iff (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    {a : ℕ} (low : Bottom T ((a:ℂ)/N)) (live : T.weight ((a:ℂ)/N) ≠ ⊥) :
    T.weight 1 = ⊥ ↔ AvoidsOne N a r := by
  refine ⟨avoids T pos per F r ph low live,fun h => ?_⟩
  by_contra ne
  obtain ⟨l,eq⟩ := (spectrum T F r ph pos per sr hol c low live 1).mp ne
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have t := (div_eq_iff p).mp eq.symm
  rw [one_mul] at t
  exact h l (by exact_mod_cast t)

#print axioms spectrum
#check spectrum
#print axioms gap_iff
end MonsterRoute.Fractional
