import MirrorAtoms
import MirrorLattice

/-! Regroup an actual restriction to the tensor factors by exact charge.
The integer q records both a discriminant residue and a lattice translate. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open Module Oscillators TensorProduct VOA
open VOA.Classification.COne VOA.Classification.COne.LatMod
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M] [Module ℂ M]

theorem digit_sum (n : ℕ) [NeZero n] (q : ℤ) :
    ((q : ZMod n).val : ℤ) + n * (q/n) = q := by
  rw [ZMod.val_intCast,Int.emod_add_mul_ediv]

theorem digit_inj {q p : ℤ} (h : (q : ZMod n) = (p : ZMod n)) (k : q/n = p/n) :
    q = p := by
  exact (digit_sum n q).symm.trans (by rw [h,k,digit_sum])

theorem digit_surj (j : ZMod n) (r : ℤ) :
    ∃ q : ℤ, (q : ZMod n) = j ∧ q/n = r := by
  let q := (j.val:ℤ) + n*r
  have h : (q : ZMod n) = j := by simp [q]
  refine ⟨q,h,?_⟩
  have e := digit_sum n q
  rw [h] at e
  have nz : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact mul_left_cancel₀ nz (add_left_cancel e)

structure Packet (V : ZMod n → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (M : Type) [AddCommGroup M] [Module ℂ M] where
  inc : ∀ j, (V j ⊗[ℂ] Lattice.Lat n) →ₗ[ℂ] M
  proj : ∀ j, M →ₗ[ℂ] (V j ⊗[ℂ] Lattice.Lat n)
  same : ∀ j x, proj j (inc j x) = x
  other : ∀ j k, j ≠ k → ∀ x, proj j (inc k x) = 0
  total : (⨆ j, LinearMap.range (inc j)) = ⊤

namespace Packet
variable {V : ZMod n → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (D : Packet V M)

def send (q : ℤ) (w : Word) : V (q:ZMod n) →ₗ[ℂ] M :=
  (D.inc q).comp ((TensorProduct.mk ℂ _ _).flip (Lattice.atom n (q/n) w))

def pickAt (j : ZMod n) (r : ℤ) (w : Word) : M →ₗ[ℂ] V j :=
  (TensorProduct.rid ℂ _).toLinearMap.comp
    (((Lattice.coord n r w).lTensor _).comp (D.proj j))

omit [NeZero n] in
theorem pick_same (j : ZMod n) (r s : ℤ) (w u : Word) (v : V j) :
    D.pickAt j r w (D.inc j (v ⊗ₜ[ℂ] Lattice.atom n s u)) =
      (if r = s ∧ w = u then (1:ℂ) else 0) • v := by
  simp only [pickAt,LinearMap.comp_apply,D.same,LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul,Lattice.coord_atom]

omit [NeZero n] in
theorem pick_other (j k : ZMod n) (r s : ℤ) (w u : Word) (v : V k)
    (ne : j ≠ k ∨ r ≠ s ∨ w ≠ u) :
    D.pickAt j r w (D.inc k (v ⊗ₜ[ℂ] Lattice.atom n s u)) = 0 := by
  by_cases h : j = k
  · subst k
    rw [D.pick_same,ite_eq_right (by tauto),zero_smul]
  simp only [pickAt,LinearMap.comp_apply,D.other j k h,map_zero]

theorem send_span (P : Submodule ℂ M) (h : ∀ q w v, D.send q w v ∈ P) : P = ⊤ := by
  have one : ∀ (j : ZMod n) (r : ℤ) w (v : V j),
      D.inc j (v ⊗ₜ[ℂ] Lattice.atom n r w) ∈ P := by
    intro j r
    obtain ⟨q,rfl,rfl⟩ := digit_surj j r
    exact h q
  apply top_unique
  rw [← D.total]
  refine iSup_le fun j => ?_
  apply LinearMap.range_le_iff_comap.mpr
  apply top_unique
  rw [← TensorProduct.span_tmul_eq_top ℂ (V j) (Lattice.Lat n),Submodule.span_le]
  rintro _ ⟨v,f,rfl⟩
  let a := (D.inc j).comp (TensorProduct.mk ℂ _ _ v)
  have e := Lattice.atom_span n (P.comap a) (fun r w => one j r w v)
  change f ∈ P.comap a
  rw [e]
  trivial

def atoms : Atoms (fun q : ℤ => V (q:ZMod n)) M where
  send := D.send
  pick q := D.pickAt q (q/n)
  same := by
    intro q w v
    exact (D.pick_same q (q/n) (q/n) w w v).trans (by simp)
  other := by
    intro q w p u e v
    apply D.pick_other (q:ZMod n) (p:ZMod n) (q/n) (p/n) w u v
    by_contra! h
    exact e.elim (fun a => a (digit_inj h.1 h.2.1)) (fun a => a h.2.2)
  total := D.send_span _ (fun q w v => Submodule.subset_span ⟨q,w,v,rfl⟩)

/-- Restriction of the current action from the lattice factor. -/
def Restricted (t : ℤ) (H : ℤ → End ℂ M) : Prop :=
  ∀ j k (v : V j) f, H k (D.inc j (v ⊗ₜ[ℂ] f)) =
    D.inc j (v ⊗ₜ[ℂ] mode ((latticeModule n (NeZero.pos n) (t+2*j.val)).YM
      (Lattice.current n)) k f)

variable {t : ℤ} {H : ℤ → End ℂ M}

theorem at_zero (h : D.Restricted t H) (q : ℤ) (w : Word) (v : V q) :
    H 0 (D.send q w v) = exactCharge t q • D.send q w v := by
  change H 0 (D.inc q (v ⊗ₜ[ℂ] Lattice.atom n (q/n) w)) =
    exactCharge t q • D.inc q (v ⊗ₜ[ℂ] Lattice.atom n (q/n) w)
  rw [h,Lattice.atom_zero,TensorProduct.tmul_smul,map_smul]
  congr 1
  unfold exactCharge
  have e : (2:ℤ)*n*(q/n)+(t+2*(q:ZMod n).val) = t+2*q := by
    linear_combination 2 * digit_sum n q
  exact_mod_cast e

theorem at_pos (h : D.Restricted t H) (q : ℤ) (w : Word) (i : Letter) (v : V q) :
    H (frequency i) (D.send q w v) =
      (Lattice.scale n*(frequency i:ℂ)*(w i:ℂ)) • D.send q (w-step i) v := by
  change H _ (D.inc q (v ⊗ₜ[ℂ] Lattice.atom n (q/n) w)) =
    _ • D.inc q (v ⊗ₜ[ℂ] Lattice.atom n (q/n) (w-step i))
  rw [h,Lattice.atom_pos,TensorProduct.tmul_smul,map_smul]

def model (h : D.Restricted t H) : StripModel (fun q : ℤ => V q) n t H :=
  D.atoms.model n t H (Lattice.scale n) (Lattice.scale_sq n (NeZero.pos n))
    (D.at_zero h) (D.at_pos h)

theorem put (h : D.Restricted t H) (q : ℤ) (v : V q) :
    (D.model h).put q v = D.inc q (v ⊗ₜ[ℂ] Lattice.atom n (q/n) 0) :=
  D.atoms.write_one q 0 v

end Packet
#print axioms Packet.atoms
#print axioms Packet.put
end MonsterRoute.Reflection.Single
end
