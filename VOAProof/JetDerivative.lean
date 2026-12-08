import FuseJets
import VOA.Moonshine.LatticeTwistedScalar

/-! Differentiation of a finite binomial expansion. The order can be
fractional or negative. Only the sampled coefficients have finite support. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1100000
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def Short (f : ℕ → M) : Prop := ∃ d, ∀ i ≥ d, f i = 0

omit [Module ℂ M] in
theorem Short.tail {f : ℕ → M} (h : Short f) : Short (fun i => f (i+1)) := by
  obtain ⟨d,t⟩ := h
  exact ⟨d,fun i hi => t _ (by omega)⟩

theorem plus {f g : ℕ → M} (a s : ℂ) (hf : Short f) (hg : Short g) :
    J a s (fun i => f i + g i) = J a s f + J a s g := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,k⟩ := hg
  have p := fun i (hi : max d e ≤ i) => h i (by omega)
  have q := fun i (hi : max d e ≤ i) => k i (by omega)
  rw [box _ _ _ (max d e) (fun i hi => by rw [p i hi,q i hi,add_zero]),
    box _ _ _ _ p,box _ _ _ _ q]
  simp only [smul_add,sum_add_distrib]

theorem raise {f : ℕ → M} (a s : ℂ) (hf : Short f) :
    J (a+1) s f = J a s f + s • J a s (fun i => f (i+1)) := by
  obtain ⟨d,h⟩ := hf
  have p : ∀ i ≥ d+1, f i = 0 := fun i hi => h i (by omega)
  rw [box _ _ _ _ p,box _ _ _ _ p,box _ _ _ d (fun i hi => h _ (by omega)),
    sum_range_succ',sum_range_succ',smul_sum,add_right_comm,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [cbinom_eq_ringChoose,Ring.choose_succ_succ,← cbinom_eq_ringChoose,
      ← cbinom_eq_ringChoose,pow_succ,smul_smul,← add_smul]
    congr 1
    ring

private theorem lower_index (a : ℂ) (i : ℕ) :
    cbinom a (i+1) * ((i:ℂ)+1) = a * cbinom (a-1) i := by
  rw [cbinom,cbinom,prod_range_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_zero,sub_zero]
  have eq : (∏ j ∈ range i, (a-((j+1:ℕ):ℂ))) = ∏ j ∈ range i, (a-1-j) := by
    apply prod_congr rfl
    intro j _
    push_cast
    ring
  rw [eq]
  have nz : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  field_simp

theorem moment {f : ℕ → M} (a s : ℂ) (hf : Short f) :
    J a s (fun i => (i:ℂ) • f i) = (a*s) • J (a-1) s (fun i => f (i+1)) := by
  obtain ⟨d,h⟩ := hf
  rw [box _ _ _ (d+1) (fun i hi => by rw [h _ (by omega),smul_zero]),
    box _ _ _ d (fun i hi => h _ (by omega)),sum_range_succ',Nat.cast_zero,zero_smul,
    smul_zero,add_zero,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add,Nat.cast_one,smul_smul,smul_smul,pow_succ]
  congr 1
  linear_combination (s^i*s) * lower_index a i

#print axioms raise
#print axioms moment
end MonsterRoute.Fractional.Jet
end
