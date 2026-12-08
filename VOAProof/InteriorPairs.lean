import LateBase

/-! Only nonzero starting rows still require a multiplication test.
Both inserted states must move, the output is the original row,
and one sufficiently high outer numerator suffices. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
open Fractional.Recovery
namespace ReturnGrid
variable {T : ReturnGrid e n} {j : Fin n} (C : T.Column j)

namespace Column

def InteriorPairs : Prop :=
  ∀ i, i ≠ T.baseIndex → ∀ x : T.cell j i,
    ∀ d y, y ∈ (T.z^C.c).twistedEigenspace n d → T.z y ≠ y →
    ∀ w, T.z w ≠ w → ∃ K : ℤ, (K+d)%n = 0 ∧ ∀ l q,
      Native.forward n C.field C.returning y w (T.put j i x) l K q =
      Native.iterate n W C.returning y w (T.put j i x) l K q

theorem interior_iff (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W) :
    C.InteriorPairs ↔ C.JointJacobi := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  rw [← C.moving_iff sv.simple]
  refine ⟨?_,fun h i _ x d y dy ny w nw => h d y dy ny w nw _⟩
  intro h d y dy ny w nw x
  let good := Residue.Late n W C.field (T.terminal j) d y w
  have one (i : Fin n) : good (T.put j i (x i)) := by
    by_cases eq : i = T.baseIndex
    · subst i
      exact base_late C forms sv sw dy w _
    exact Residue.late_of_one C.truncation (h i eq (x i) d y dy ny w nw)
  have sum (s : Finset (Fin n)) : good (∑ i ∈ s, T.put j i (x i)) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];exact Residue.zero_source
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact Residue.Late.source (one i) C.truncation ih
  have all := sum univ
  rw [T.sum_put] at all
  exact Residue.Late.one all

theorem compatible_interior (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W) :
    (∃ M : TwistedModule (T.z^C.c) n (T.space j),
      M.weight = T.grade j ∧ Returns (T := T) M.YM (T.terminal j)) ↔ C.InteriorPairs :=
  (C.compatible_iff sv.simple).trans (C.interior_iff forms sv sw).symm

#print axioms compatible_interior
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
