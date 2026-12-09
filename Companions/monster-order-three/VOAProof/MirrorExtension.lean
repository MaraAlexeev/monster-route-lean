import MirrorResult
import MirrorPacket

/-! Reduction to ordinary extension and restriction data over the
actual rank-one lattice VOA. The assumptions describe a conformal
tensor inclusion and the two finite decompositions in the paper.
No assumption about highest subspaces or automorphisms is needed. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open VOA VOA.Classification.COne VOA.Classification.COne.LatMod
open Module Canonical Canonical.Subdivision TensorProduct
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U E : Obj} {M : Type} [AddCommGroup M] [Module ℂ M]

abbrev rankOne (n : ℕ) [NeZero n] := V2m n (NeZero.pos n)

theorem atom_vac (n : ℕ) [NeZero n] :
    Lattice.atom n 0 0 = (rankOne n).vacuum := by
  change VOA.LatGen.latStateGen _ (Lattice.mon n 0) (0:ℤ) =
    VOA.LatGen.latStateGen _ (1:VOA.HeisenbergN.FockN _) (0:ℤ)
  have e : Lattice.powers n 0 = 0 := by
    ext j
    obtain ⟨i,rfl⟩ := (Lattice.letter n).surjective j
    rw [Lattice.powers_at]
    rfl
  simp [Lattice.mon,e]

abbrev block (L : Label n → LWModule U.V) (t : ℤ) (j : ZMod n) :=
  L ((t:ZMod n)+j,-j)

abbrev family (L : Label n → LWModule U.V) (t : ℤ) (j : ZMod n) :=
  (block (U := U) L t j).carrier

structure Restriction (L : Label n → LWModule U.V) (t : ℤ)
    (D : Packet (family (U := U) L t) M)
    (base : U.A → ℤ → End ℂ M) (lat : Lattice.Lat n → ℤ → End ℂ M) : Prop where
  left : ∀ j u k v f, D.inc j
    (mode ((block (U := U) L t j).isMod.YM u) k v ⊗ₜ[ℂ] f) =
    base u k (D.inc j (v ⊗ₜ[ℂ] f))
  right : ∀ j b k v f, lat b k (D.inc j (v ⊗ₜ[ℂ] f)) =
    D.inc j (v ⊗ₜ[ℂ] mode ((latticeModule n (NeZero.pos n) (t+2*j.val)).YM b) k f)

structure Extension (L : Label n → LWModule U.V) (E : Obj) (X : OrdVModule E.V M) where
  dual : E.V.SelfDual
  base : U.A →ₗ[ℂ] E.A
  lat : Lattice.Lat n →ₗ[ℂ] E.A
  vacuum : base U.V.vacuum = E.V.vacuum
  stress : E.V.conformalVector = base U.V.conformalVector + lat (rankOne n).conformalVector
  product : ∀ b k f, lat ((rankOne n).smul b k f) = E.V.smul (lat b) k (lat f)
  grade : ∀ b ∈ (rankOne n).grading 1, lat b ∈ E.V.grading 1
  states : Packet (family (U := U) L 0) E.A
  modules : Packet (family (U := U) L 1) M
  even : Restriction (U := U) L 0 states
    (fun u => mode (E.V.Y (base u))) (fun b => mode (E.V.Y (lat b)))
  odd : Restriction (U := U) L 1 modules
    (fun u k => op X k (base u)) (fun b k => op X k (lat b))
  unit : U.A ≃ₗ[ℂ] parts L 0 0
  adjoint : ∀ u k v, unit (U.V.smul u k v) =
    mode ((L (label n 0 0)).isMod.YM u) k (unit v)
  normalize : ∀ u, states.inc ((0:ℤ):ZMod n) (unit u ⊗ₜ[ℂ] (rankOne n).vacuum) = base u

namespace Extension
variable {L : Label n → LWModule U.V} {X : OrdVModule E.V M}
    (D : Extension (U := U) L E X)

def h : E.V.grading 1 :=
  ⟨D.lat (Lattice.current n),D.grade _ (Lattice.current_grade n (NeZero.pos n))⟩

theorem states_current : D.states.Restricted 0 (mode (E.V.Y D.h.val)) :=
  fun j k => D.even.right j (Lattice.current n) k

theorem modules_current : D.modules.Restricted 1 (fun k => op X k D.h.val) :=
  fun j k => D.odd.right j (Lattice.current n) k

def state : StateStrip L D.h := D.states.model D.states_current
def other : OtherStrip L D.h X := D.modules.model D.modules_current

theorem base_eq (u : U.A) : embed L D.state D.unit u = D.base u := by
  change (D.states.model D.states_current).put 0 (D.unit u) = D.base u
  rw [Packet.put,Int.zero_ediv,atom_vac,D.normalize]

def coset : Coset L E.V X where
  dual := D.dual
  h := D.h
  even := D.state
  odd := D.other
  unit := D.unit
  adjoint := D.adjoint
  vacuum := (D.base_eq _).trans D.vacuum
  stress := by
    rw [D.base_eq,D.stress,Lattice.stress n (NeZero.pos n),map_smul,D.product]
    exact (add_sub_cancel_right _ _).symm
  states := by
    intro q u k v
    rw [D.base_eq]
    change (D.states.model D.states_current).put q _ =
      E.V.smul _ k ((D.states.model D.states_current).put q v)
    rw [Packet.put,Packet.put]
    exact D.even.left q u k v _
  modules := by
    intro q u k v
    rw [D.base_eq]
    change (D.modules.model D.modules_current).put q _ =
      op X k _ ((D.modules.model D.modules_current).put q v)
    rw [Packet.put,Packet.put]
    exact D.odd.left q u k v _

include D in
theorem one_coset : OneCoset (U := U) L := ⟨E,M,_,_,X,⟨D.coset⟩⟩

include D in
theorem mirror (grid : SplitFusion (U := U) L) (quiet : U.quiet)
    (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  single_mirror grid D.one_coset quiet weight

end Extension
#print axioms Extension.one_coset
#print axioms Extension.mirror
end MonsterRoute.Reflection.Single
end
