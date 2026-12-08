import DistinctPairs

/-! The remaining tests run through three distinct rows, including
the original one. For order two there are no such triples. -/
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
open Residue

theorem distinct_iff (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W) :
    C.DistinctPairs ↔ C.JointJacobi := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  constructor
  · intro h
    apply (C.interior_iff forms sv sw).mp
    intro k nk x d y dy _ w _
    apply Residue.Late.one
    refine C.by_outer dy _ ?_
    intro i u du bu
    by_cases zero : i = T.baseIndex
    · subst i
      change u ∈ part T.z (T.a^0)⁻¹ at bu
      rw [pow_zero T.a,inv_one] at bu
      apply late_of_one C.truncation
      exact Native.one_of_identity C.truncation u w _ (fun l K q ok =>
        (C.at_ordinary _ _ _ _ _ _).mpr (C.fixed_outer sv.simple du (fixed.mp bu) w _ l K q ok))
    apply C.restrict_inner sv.simple i k bu
    have ph := avg_mem T.period (div_ne_zero (T.nz i) (T.nz k))
      (by rw [div_pow,T.root_eq,T.root_eq,div_one]) w
    apply late_of_one C.truncation
    by_cases eq : i = k
    · subst i
      rw [div_self (T.nz k)] at ph ⊢
      obtain ⟨v,ev⟩ := (T.fx _).mp (fixed.mp ph)
      rw [← ev]
      exact Native.one_of_identity C.truncation u _ _ (fun l K q ok =>
        (C.at_ordinary _ _ _ _ _ _).mpr (C.mixed_right sv.simple du v _ l K q ok))
    exact h i k zero nk eq d u du bu _ ph x
  intro joint i k _ _ _ d y dy _ w _ x
  have p := (C.projected_iff sv.simple).mp ((C.moving_iff sv.simple).mpr joint)
  exact Native.one_of_identity C.truncation y w _ (fun l K q ok =>
    (C.at_ordinary _ _ _ _ _ _).mpr (p d y dy w _ l K q ok))

theorem joint_two {e : ExtendsFixed g W} {T : ReturnGrid e 2} {j : Fin 2} (C : T.Column j)
    (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W) :
    C.JointJacobi := by
  apply (C.distinct_iff forms sv sw).mp
  intro i k hi hk ne
  have a : T.baseIndex.val = 0 := rfl
  exact (ne (by omega)).elim

end Column

theorem reverse_two (sv : StronglyRational V) (sw : StronglyRational W) (cy : Cyclic 2 e) :
    ∃ T : ReturnGrid e 2, PositiveRows T ∧ Cyclic 2 T.back := by
  obtain ⟨hn,ord,z,c,pr,oz,fx,edges⟩ := cy
  obtain ⟨T,p,_,_,forms⟩ := matched_rows sv sw hn ord pr oz fx edges
  exact ⟨T,p,T.reverse_move sv.simple ord hn p (fun _ _ _ => Column.joint_two _ forms sv sw)⟩

#print axioms Column.distinct_iff
#print axioms reverse_two
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
