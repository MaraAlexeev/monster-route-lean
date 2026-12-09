import MirrorTensor
import MirrorCharges
import PrimeCopies

/-! The exact use of the external cyclic extension and coset theorem
in §4. State it once for arbitrary cyclic subgroups of the tensor
discriminant group. An existing source copy supplies the adjoint
identification at the origin. The extension theorem remains a hypothesis. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open VOA Module Canonical Canonical.Subdivision
open VOA.Classification.COne VOA.Classification.COne.LatMod
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

/-- The two factors of an ordered list of tensor simple modules. -/
structure LabelList (n : ℕ) where
  row : ZMod n → Label n
  p : ZMod n → ℤ

namespace LabelList
variable (d : LabelList n)
def point (i : ZMod n) : Triple n := (d.row i,(d.p i : ZMod (2*n)))

/-- The weight residue is c/(4n) throughout the list. The lift
independence used here is residue_lifts. -/
def Residue (c : ℤ) : Prop :=
  ∀ i, ∃ a b : ℤ, d.row i = ((a:ZMod n),(b:ZMod n)) ∧
    4*(n:ℤ) ∣ numerator a b (d.p i) - c

def bounded : Prop := ∀ i, 0 ≤ d.p i ∧ d.p i < 2*n

abbrev carrier (L : Label n → LWModule U.V) (i : ZMod n) := (L (d.row i)).carrier

structure Acts (L : Label n → LWModule U.V) {M : Type} [AddCommGroup M] [Module ℂ M]
    (base : U.A → ℤ → End ℂ M) (lat : Lattice.Lat n → ℤ → End ℂ M) where
  packet : Packet (d.carrier (U := U) L) M
  left : ∀ i u k v f, packet.inc i
    (mode ((L (d.row i)).isMod.YM u) k v ⊗ₜ[ℂ] f) =
    base u k (packet.inc i (v ⊗ₜ[ℂ] f))
  right : ∀ i b k v f, lat b k (packet.inc i (v ⊗ₜ[ℂ] f)) =
    packet.inc i (v ⊗ₜ[ℂ] mode ((latticeModule n (NeZero.pos n) (d.p i)).YM b) k f)

end LabelList

/-- External input, specialized to cyclic subgroups of order n.
The first list parametrizes an isotropic subgroup. Constancy of Q
on the second list, a translate, expresses orthogonality. -/
def CyclicCosets (L : Label n → LWModule U.V) : Prop :=
  ∀ a b : LabelList n, a.bounded → b.bounded →
    (∀ i j, a.point (i+j) = a.point i + a.point j) → Function.Injective a.point →
    (∀ i, b.point i = b.point 0 + a.point i) →
    a.Residue 0 → (∃ c, b.Residue c) →
    ∃ (E : Obj) (N : Type) (_add : AddCommGroup N) (_mod : Module ℂ N) (T : OrdVModule E.V N),
      E.V.IsSimple ∧ ∃ (f : U.A →ₗ[ℂ] E.A) (g : Lattice.Lat n →ₗ[ℂ] E.A),
      E.V.conformalVector = f U.V.conformalVector + g (rankOne n).conformalVector ∧
      Nonempty (a.Acts (U := U) L (fun u => mode (E.V.Y (f u))) (fun z => mode (E.V.Y (g z)))) ∧
      Nonempty (b.Acts (U := U) L (fun u k => op T k (f u)) (fun z k => op T k (g z)))

def labelsAt (n : ℕ) (t : ℤ) : LabelList n := ⟨fun i => ((t:ZMod n)+i,-i),fun i => t+2*i.val⟩

theorem labelsAt_point (t : ℤ) (i : ZMod n) : (labelsAt n t).point i = tag n t i.val := by
  simp [LabelList.point,labelsAt,tag]

theorem labelsAt_bound (t : ℤ) (l : 0 ≤ t) (h : t ≤ 1) : (labelsAt n t).bounded := by
  intro i
  have := i.val_lt
  simp only [labelsAt]
  omega

theorem labelsAt_residue (t : ℤ) : (labelsAt n t).Residue (t^2) := by
  intro i
  refine ⟨t+i.val,-(i.val:ℤ),by simp [labelsAt],?_⟩
  rw [show (labelsAt n t).p i = t+2*i.val from rfl,tag_norm,sub_self]
  exact dvd_zero _

theorem labelsAt_add (i j : ZMod n) :
    (labelsAt n 0).point (i+j) = (labelsAt n 0).point i + (labelsAt n 0).point j := by
  rw [labelsAt_point,labelsAt_point,labelsAt_point,← tag_add,zero_add,tag_eq]
  simp

theorem labelsAt_injective : Function.Injective (labelsAt n 0).point := by
  intro i j e
  rw [labelsAt_point,labelsAt_point,tag_eq] at e
  simpa using e

theorem labelsAt_translate (i : ZMod n) :
    (labelsAt n 1).point i = (labelsAt n 1).point 0 + (labelsAt n 0).point i := by
  rw [labelsAt_point,labelsAt_point,labelsAt_point,← tag_add]
  simp

theorem origin {S : AddSubgroup (Label n)} (A : Subdivision.Copy U X L S) :
    ∃ e : U.A ≃ₗ[ℂ] parts L 0 0, ∀ u k v, e (U.V.smul u k v) =
      mode ((L (label n 0 0)).isMod.YM u) k (e v) := by
  suffices h : ∃ e : U.A ≃ₗ[ℂ] (L (0:S).val).carrier, ∀ u k v, e (U.V.smul u k v) =
      mode ((L (0:S).val).isMod.YM u) k (e v) by
    have e : label n 0 0 = (0:S).val := by simp [label]
    unfold parts
    rw [e]
    exact h
  let f := (A.get 0).comp A.j.f
  have back (u) : A.put 0 (f u) = A.j.f u :=
    (A.right _ _).trans ((A.base _).mpr ⟨u,rfl⟩)
  have inj : Function.Injective f := fun u v e =>
    A.j.inj ((back u).symm.trans ((congrArg (A.put 0) e).trans (back v)))
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨u,e⟩ := (A.base _).mp (A.into 0 v)
    exact ⟨u,A.injective 0 ((back u).trans e)⟩
  refine ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,fun u k v => ?_⟩
  change A.get 0 (A.j.f _) = _
  rw [A.j.hom.map_smul,A.read]
  rfl

theorem cyclic_one_coset (ems : CyclicCosets (U := U) L)
    {S : AddSubgroup (Label n)} (A : Subdivision.Copy U X L S) (su : StronglyRational U.V) :
    OneCoset (U := U) L := by
  obtain ⟨E,N,add,mod,T,s,f,g,h,⟨a⟩,⟨b⟩⟩ := ems (labelsAt n 0) (labelsAt n 1)
    (labelsAt_bound _ le_rfl zero_le_one) (labelsAt_bound _ zero_le_one le_rfl)
    labelsAt_add labelsAt_injective labelsAt_translate (by simpa using labelsAt_residue (n := n) 0)
    ⟨_,labelsAt_residue 1⟩
  obtain ⟨e,he⟩ := origin A
  let D : TensorData (U := U) L E T :=
    ⟨s,f,g,h,a.packet,b.packet,⟨a.left,a.right⟩,⟨b.left,b.right⟩,e,he⟩
  exact D.one_coset su

#print axioms cyclic_one_coset

/-- Paper §4 with the cyclic tensor extension theorem exposed. -/
theorem cyclic_mirror (ems : CyclicCosets (U := U) L) (grid : SplitFusion (U := U) L)
    {S : AddSubgroup (Label n)} (A : Subdivision.Copy U X L S) (su : StronglyRational U.V)
    (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  single_mirror grid (cyclic_one_coset ems A su) quiet weight

#print axioms cyclic_mirror

end MonsterRoute.Reflection.Single
end
