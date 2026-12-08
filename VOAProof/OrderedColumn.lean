import ReverseColumns
import ObserveJacobi

/-! Only one ordered association equation per pair and vector is
needed in each constructed column. The cutoff may depend on all three. -/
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

/-- The first numerator K is fixed for the entire family in p and m. -/
def Ordered : Prop :=
  ∀ l u, u ∈ (T.z^C.c).twistedEigenspace n l → ∀ v x,
    ∃ K : ℤ, (K+l)%n = 0 ∧ ∀ p m,
      Native.forward n C.field C.field u v x p K m = Native.iterate n W C.field u v x p K m

theorem ordered_iff : C.Ordered ↔ C.JointJacobi := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  constructor
  · intro one
    have H : Native.Assoc n (T.z^C.c) C.field C.field :=
      ⟨fun k x => by rw [C.vacuum]; split <;> rfl,C.truncation,C.support,C.support,one⟩
    intro l u hu v x p k m ok
    exact Native.full H (by rw [pow_right_comm,T.period,one_pow]) hu v x p k m ok
  · intro jac l u hu v x
    exact Native.one_of_identity C.truncation u v x (fun l k m ok => jac _ _ hu v x l k m ok)

end Column

theorem reverse_of_ordered (sv : V.IsSimple) (ord : orderOf g = n) (hn : 1 < n)
    (positive : PositiveRows T)
    (ordered : ∀ d : ℕ, 0 < d → d < n → (T.atPower d).Ordered) :
    Cyclic n T.back :=
  T.reverse_move sv ord hn positive fun d hd lt => (T.atPower d).ordered_iff.mp (ordered d hd lt)

#print axioms Column.ordered_iff
#print axioms reverse_of_ordered
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
