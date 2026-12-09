import MirrorOscillator

/-! Assemble a rank-one oscillator model from a spanning family of
independent coefficient spaces. The index q is the exact momentum. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open Module DirectSum Oscillators
set_option maxHeartbeats 2000000
variable (V : ℤ → Type) [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    {M : Type} [AddCommGroup M] [Module ℂ M]

def unitAt (q : ℤ) (w : Word) (v : V q) : Strip V :=
  lof ℂ _ (fun j => Space (V j)) q (Finsupp.single w v)

theorem unit_at (q : ℤ) (w : Word) (v : V q) :
    unitAt V q w v q = Finsupp.single w v := DirectSum.lof_apply ℂ q _

theorem unit_off {q r : ℤ} (e : q ≠ r) (w : Word) (v : V q) :
    unitAt V q w v r = 0 := by
  change component ℂ _ (fun j => Space (V j)) r (lof ℂ _ _ q (Finsupp.single w v)) = 0
  rw [component.of,dite_eq_right e]

theorem by_unit (P : Strip V → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ q w v, P (unitAt V q w v)) (x : Strip V) : P x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | add _ _ a b => exact add _ _ a b
  | of q y =>
    change P (lof ℂ _ (fun j => Space (V j)) q y)
    induction y using Finsupp.induction_linear with
    | zero => rwa [map_zero]
    | add _ _ a b => rw [map_add];exact add _ _ a b
    | single w v => exact one q w v

structure Atoms (M : Type) [AddCommGroup M] [Module ℂ M] where
  send : ∀ q, Word → V q →ₗ[ℂ] M
  pick : ∀ q, Word → M →ₗ[ℂ] V q
  same : ∀ q w v, pick q w (send q w v) = v
  other : ∀ q w r u, q ≠ r ∨ w ≠ u → ∀ v, pick q w (send r u v) = 0
  total : Submodule.span ℂ {x | ∃ q w v, send q w v = x} = ⊤

namespace Atoms
variable {V} (D : Atoms V M)

def write : Strip V →ₗ[ℂ] M :=
  DirectSum.toModule ℂ ℤ M (fun q => Finsupp.lsum ℂ (D.send q))

theorem write_one (q w v) : D.write (unitAt V q w v) = D.send q w v := by
  rw [write,unitAt,DirectSum.toModule_lof,Finsupp.lsum_single]

theorem read_write (q w) (x : Strip V) : D.pick q w (D.write x) = x q w := by
  refine by_unit V (fun x => D.pick q w (D.write x) = x q w) (by simp)
    (fun _ _ a b => by rw [map_add,map_add,a,b];rfl) ?_ x
  intro r u v
  rw [D.write_one]
  by_cases h : q = r
  · subst r
    rw [unit_at]
    by_cases e : w = u
    · subst u; rw [D.same,Finsupp.single_eq_same]
    rw [D.other _ _ _ _ (.inr e),Finsupp.single_eq_of_ne e]
  rw [D.other _ _ _ _ (.inl h),unit_off V (Ne.symm h)]
  rfl

def equiv : Strip V ≃ₗ[ℂ] M := LinearEquiv.ofBijective D.write (by
  constructor
  · intro x y e
    exact DFinsupp.ext (fun q => Finsupp.ext fun w => by rw [← D.read_write,← D.read_write,e])
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← D.total]
  apply Submodule.span_le.mpr
  rintro x ⟨q,w,v,rfl⟩
  exact ⟨_,D.write_one q w v⟩)

theorem unpack (q w v) : D.equiv.symm (D.send q w v) = unitAt V q w v :=
  D.equiv.symm_apply_eq.mpr (D.write_one q w v).symm

variable (n : ℕ) (t : ℤ) (H : ℤ → End ℂ M) (scale : ℂ) (sq : scale*scale = 2*(n:ℂ))
    (hz : ∀ q w v, H 0 (D.send q w v) = exactCharge t q • D.send q w v)
    (hp : ∀ q w i v, H (frequency i) (D.send q w v) =
      (scale*(frequency i:ℂ)*(w i:ℂ)) • D.send q (w-step i) v)

def model : StripModel V n t H where
  scale := scale
  scale_sq := sq
  split := D.equiv.symm
  zero := by
    intro q x
    rw [← D.equiv.apply_symm_apply x]
    generalize D.equiv.symm x = f
    induction f using by_unit V with
    | zero => simp
    | add _ _ a b =>
      rw [map_add,map_add,map_add,map_add,DFinsupp.add_apply,DFinsupp.add_apply,a,b]
      rw [smul_add]
    | one r w v =>
      change D.equiv.symm (H 0 (D.write (unitAt V r w v))) q =
        exactCharge t q • D.equiv.symm (D.write (unitAt V r w v)) q
      rw [D.write_one,hz,map_smul,D.unpack,DFinsupp.smul_apply]
      by_cases h : r = q
      · subst r;rfl
      rw [unit_off V h,smul_zero,smul_zero]
  pos := by
    intro q i x
    rw [← D.equiv.apply_symm_apply x]
    generalize D.equiv.symm x = f
    induction f using by_unit V with
    | zero => simp
    | add _ _ a b =>
      rw [map_add,map_add,map_add,map_add,DFinsupp.add_apply,DFinsupp.add_apply,a,b]
      simp only [map_add,smul_add]
    | one r w v =>
      change D.equiv.symm (H (frequency i) (D.write (unitAt V r w v))) q =
        (scale*(frequency i:ℂ)) • erase i (D.equiv.symm (D.write (unitAt V r w v)) q)
      rw [D.write_one,hp,map_smul,D.unpack,D.unpack,DFinsupp.smul_apply]
      by_cases h : r = q
      · subst r
        rw [unit_at,unit_at,erase_word,smul_smul]
      rw [unit_off V h,unit_off V h,map_zero,smul_zero,smul_zero]

end Atoms
#print axioms Atoms.model
end MonsterRoute.Reflection.Single
end
