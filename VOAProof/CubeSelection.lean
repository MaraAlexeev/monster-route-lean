import CubeGrades
noncomputable section
namespace MonsterRoute.Three
open VOA MonsterRoute.Torsion
variable {p : ℕ} [hp : Fact p.Prime]
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {L : Plane p → LWModule U}

/-- The converse on arbitrary occupied weight spaces. This lets the
integral-part test on an actual tensor twist read off its support. -/
theorem integral_weights (s : Spectrum L) (y : Grid3 p) (u v w : ℂ)
    (a : (L y.1).isMod.weight u ≠ ⊥) (b : (L y.2.1).isMod.weight v ≠ ⊥)
    (c : (L y.2.2).isMod.weight w ≠ ⊥) :
    (∃ n : ℤ, u+v+w = n) ↔ quadratic3 y = 0 := by
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨i,hi⟩ := s.residue y.1.1 y.1.2 _ a
    obtain ⟨j,hj⟩ := s.residue y.2.1.1 y.2.1.2 _ b
    obtain ⟨k,hk⟩ := s.residue y.2.2.1 y.2.2.2 _ c
    rw [hi,hj,hk] at e
    have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have d : ((y.1.1*y.1.2).val:ℂ) + (y.2.1.1*y.2.1.2).val + (y.2.2.1*y.2.2.2).val =
        (n-(i:ℂ)-j-k)*p := by
      field_simp at e
      linear_combination e
    have t : ((y.1.1*y.1.2).val:ℤ) + (y.2.1.1*y.2.1.2).val + (y.2.2.1*y.2.2.2).val =
        (n-i-j-k)*p := by exact_mod_cast d
    simpa [quadratic3] using congrArg (fun z : ℤ => (z : ZMod p)) t
  · intro h
    obtain ⟨n,hn⟩ := integral3 s y h
    obtain ⟨i,hi⟩ := (L y.1).isLow u a
    obtain ⟨j,hj⟩ := (L y.2.1).isLow v b
    obtain ⟨k,hk⟩ := (L y.2.2).isLow w c
    refine ⟨(n:ℤ)+i+j+k,?_⟩
    unfold floor3 at hn
    rw [hi,hj,hk]
    push_cast
    linear_combination hn

/-- At power zero the fixed eigenphase selects the summands.
At a nonzero power the integral weight test selects the same ones. -/
theorem cyclic_selection (s : Spectrum L) (a i j k : ZMod p) (u v w : ℂ)
    (x : (L (a,i)).isMod.weight u ≠ ⊥) (y : (L (a,j)).isMod.weight v ≠ ⊥)
    (z : (L (k,a)).isMod.weight w ≠ ⊥) :
    (if a = 0 then i+j+k = 0 else ∃ n : ℤ, u+v+w = n) ↔ k = -(i+j) := by
  rw [integral_weights s ((a,i),(a,j),(k,a)) u v w x y z]
  change (if a = 0 then i+j+k = 0 else a*i+a*j+k*a = 0) ↔ _
  rw [show a*i+a*j+k*a = a*(i+j+k) by ring]
  have t : i+j+k = 0 ↔ k = -(i+j) := by rw [eq_neg_iff_add_eq_zero,add_comm k]
  by_cases h : a = 0 <;> simp only [h,ite_true,ite_false,mul_eq_zero,false_or] <;> exact t

#print axioms integral_weights
#print axioms cyclic_selection
end MonsterRoute.Three
