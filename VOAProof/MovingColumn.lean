import PropagateResidue
import OrderedTerminal
import FocusColumn
import ReverseColumns

/-! Detect all of twisted Jacobi in the ordinary row. One more
insertion distinguishes the rows. Moving the observation across
that insertion is the three-residue argument. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)


namespace Column
variable {T} (C : T.Column j)

theorem reads (sv : V.IsSimple) (p : C.MovingPairs) (t : ℂ) :
    Residue.Reads n (T.z^C.c) C.field (T.focus j t) := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  refine ⟨C.truncation,C.focus_below t,?_⟩
  rintro u v x l k m ⟨a,hu,ok⟩
  apply (Residue.translated C.truncation _ _ _ _ _ _).mp
  apply (Native.project _ _ C.truncation _ _ _ _ _ _).mpr
  exact T.focus_eq ((C.projected_iff sv).mp p a u hu v x l k m ok) t

theorem moving_iff (sv : V.IsSimple) : C.MovingPairs ↔ C.JointJacobi := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  constructor
  · intro p a u hu v x l k m ok
    change Native.identity n W C.field C.field u v x l k m
    refine Native.from_residues (g := T.z^C.c) (by rw [pow_right_comm,T.period,one_pow])
      C.truncation C.support C.support ?_ hu v x l k m ok
    intro a b u v hu hv x l k m ok ov
    unfold Native.identity
    apply C.separate sv
    intro t w h
    let L := Residue.view C.field (T.focus j t) w h
    have jac := Residue.propagate (C.reads sv p t) w h
      (u := u) (v := v) (k := k) (m := m) ⟨a,hu,ok⟩ ⟨b,hv,ov⟩ x l
    exact (Native.project C.field L C.truncation _ _ _ _ _ _).mp
      ((Residue.translated C.truncation _ _ _ _ _ _).mpr jac)
  · intro jac
    apply (C.projected_iff sv).mpr
    exact fun a u hu v x l k m ok => congrArg (T.terminal j) (jac a u hu v x l k m ok)

theorem compatible_moving (sv : V.IsSimple) :
    (∃ M : TwistedModule (T.z^C.c) n (T.space j),
      M.weight = T.grade j ∧ Returns (T := T) M.YM (T.terminal j)) ↔ C.MovingPairs :=
  (C.compatible_iff sv).trans (C.moving_iff sv).symm

end Column

theorem reverse_of_moving (sv : V.IsSimple) (ord : orderOf g = n) (hn : 1 < n)
    (positive : PositiveRows T)
    (pairs : ∀ d : ℕ, 0 < d → d < n → (T.atPower d).MovingPairs) :
    Cyclic n T.back :=
  T.reverse_move sv ord hn positive fun d hd lt => ((T.atPower d).moving_iff sv).mp (pairs d hd lt)

#print axioms Column.moving_iff
#print axioms Column.compatible_moving
#print axioms reverse_of_moving
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
