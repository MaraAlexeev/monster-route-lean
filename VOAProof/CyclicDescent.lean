import PrimeDescent
import FixedRestriction

/-! Cyclic C₂ descent in the strongly finite setting, requiring just
simplicity and C₂-cofiniteness. Iterate prime descent through actual
fixed copies, so the final algebra may be presented independently. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA Products Canonical
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 4096
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ}

theorem descend (I : FixedCopy W g) (simple : V.IsSimple) (finite : C2Cofinite V)
    (pos : 0 < n) (per : g^n = 1) : C2Cofinite W := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases e : n = 1
    · rw [e,pow_one] at per
      exact prime I simple finite Nat.prime_two (by rw [per,one_pow])
    have p := Nat.minFac_prime e
    obtain ⟨m,eq⟩ := Nat.minFac_dvd n
    have pm : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at eq;omega)
    have lt : m < n := by
      calc
        m = 1*m := (one_mul _).symm
        _ < n.minFac*m := Nat.mul_lt_mul_of_pos_right p.one_lt pm
        _ = n := eq.symm
    have ep : (g^m)^n.minFac = 1 := by rw [← pow_mul,mul_comm,← eq,per]
    let J := Reflection.original (g^m)
    obtain ⟨t,r,⟨K⟩⟩ := restrict I m J
    exact ih m lt K (simple_copy J simple p.pos ep) (prime J simple finite p ep) pm r

theorem fixed (simple : V.IsSimple) (finite : C2Cofinite V) (pos : 0 < n) (per : g^n = 1) :
    C2Cofinite (fixedTheory g) :=
  descend (Reflection.original g) simple finite pos per

theorem strong_copy (I : FixedCopy W g) (strong : StronglyFinite V)
    (pos : 0 < n) (per : g^n = 1) : StronglyFinite W := by
  have s := simple_copy I strong.simple pos per
  refine ⟨s,(VertexOperatorAlgebra.selfDual_iff s).mpr ?_,
    descend I strong.simple strong.c2Cofinite pos per⟩
  intro x m
  apply I.j.inj
  rw [I.j.hom.map_L I.j.conformal,map_zero]
  exact (VertexOperatorAlgebra.selfDual_iff strong.simple).mp strong.selfDual _ (I.j.grade _ m)

#print axioms strong_copy
#print axioms descend
#print axioms fixed
end MonsterRoute.CyclicFinite
