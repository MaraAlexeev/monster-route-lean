import MirrorBuild
import MirrorDensity

/-! It suffices to know the projective field identities on the chosen
tensor summands. The neutral action is irreducible on each summand
by density and the known irreducibility of the actual lattice module.
Simplicity, self-duality, both ordinary objects and the simultaneous
swap then follow. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Integral.Data
open VOA Module TensorProduct Canonical.Subdivision
open VOA.Classification.COne VOA.Classification.COne.LatMod
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {A M : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {D : Gluing.Fields (ZMod n) A} {C : Gluing.Conformal D}
    {L : Label n → LWModule U.V} {R : CosetFields C M}
    (B : Data (U := U) L R)

theorem base_action (i : ZMod n) (u k z) :
    B.states.inc i ((mode ((block (U := U) L 0 i).isMod.YM u) k).rTensor (Lattice.Lat n) z) =
      mode (D.Y (B.base u)) k (B.states.inc i z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x f => rw [LinearMap.rTensor_tmul];exact B.even.left i u k x f
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]

theorem lat_action (i : ZMod n) (b k z) :
    B.states.inc i ((mode ((latticeModule n (NeZero.pos n) (0+2*i.val)).YM b) k).lTensor
      (family (U := U) L 0 i) z) = mode (D.Y (B.lat b)) k (B.states.inc i z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x f => rw [LinearMap.lTensor_tmul];exact (B.even.right i b k x f).symm
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]

include B in
theorem pieces (grid : SplitFusion (U := U) L) : IrreduciblePieces D := by
  rintro i I stable ⟨x,m,h,nx⟩ y hy
  let P := I.comap (B.states.inc i)
  have e := (B.sector i x).symm.trans h
  have nz : P ≠ ⊥ := by
    intro bot
    have t : B.states.proj i x ∈ P := show B.states.inc i _ ∈ I by rwa [e]
    have z := (Submodule.mem_bot ℂ).mp (bot ▸ t)
    rw [z,map_zero] at e
    exact nx e.symm
  have top : P = ⊤ := Density.full (block (U := U) L 0 i) (grid.simple _)
    (latticeModule n (NeZero.pos n) (0+2*i.val)) (latticeModule_isIrreducible _ _ _) P
    (fun u k z m => by
      rw [Submodule.mem_comap,B.base_action]
      exact stable _ (B.base_zero _) _ _ m)
    (fun b k z m => by
      rw [Submodule.mem_comap,B.lat_action]
      exact stable _ (B.lat_zero _) _ _ m)
    nz
  have t : B.states.proj i y ∈ P := by rw [top];trivial
  exact ((B.sector i y).symm.trans hy) ▸ (show B.states.inc i _ ∈ I from t)

include B in
theorem realized (su : StronglyRational U.V) (grid : SplitFusion (U := U) L) :
    OneCoset (U := U) L :=
  B.one_coset su (B.pieces grid)

include B in
theorem raw_mirror (su : StronglyRational U.V) (grid : SplitFusion (U := U) L)
    (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  single_mirror grid (B.realized su grid) quiet weight

#print axioms realized
#print axioms raw_mirror
end MonsterRoute.Reflection.Single.Integral.Data
end
