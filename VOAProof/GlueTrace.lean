import GluedVOA

/-! The diagonal phase from the four discriminant labels vanishes on
the gluing subgroup. Either convention for the sign of the trace works. -/
namespace MonsterRoute.Gluing
open Reflection
variable {n : ℕ}

/-- Record the quadratic trace on one choice of representatives at
each label. The sign may depend on the convention for exchanging fields. -/
def TraceLaw (P : Cocycle (glue n) Phase) : Prop :=
  ∀ x, ∃ p q i j ε : ℤ, label n p q i j = x.val ∧ (ε = 1 ∨ ε = -1) ∧
    scalar (P.O x x) = Complex.exp
      ((ε:ℂ) * ((((p:ℚ)^2/(4*n) + (q:ℚ)^2/(4*n*factor n) + (i:ℚ)*j/n):ℚ):ℂ) *
        (2 * Real.pi * Complex.I))

theorem trace_zero (hn : 1 < n) {P : Cocycle (glue n) Phase} (law : TraceLaw P)
    (x : glue n) : P.O x x = 0 := by
  obtain ⟨p,q,i,j,ε,eq,_,h⟩ := law x
  obtain ⟨z,hz⟩ := glue_isotropic hn (p := p) (q := q) (i := i) (j := j)
    (by rw [eq]; exact x.property)
  have t : scalar (P.O x x) = 1 := by
    rw [h,hz,Complex.exp_eq_one_iff]
    exact ⟨ε*z,by push_cast; rfl⟩
  change (P.O x x).toMul = (1 : ℂˣ)
  exact Units.ext t

theorem build_from_trace {A : Type} [AddCommGroup A] [Module ℂ A] [Fintype (glue n)]
    (hn : 1 < n) {D : Fields (glue n) A} (C : Conformal D) (law : TraceLaw D.P) :
    ∃ V, C.Extends V := circle_extension hn C (trace_zero hn law)

#print axioms trace_zero
#print axioms build_from_trace
end MonsterRoute.Gluing
