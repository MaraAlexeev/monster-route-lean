import NeutralPlacement
import GridOpposites

/-! Place arbitrary row vectors by projecting to the phase selected
by the exact momentum. The common action is unchanged. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

theorem res_minus (hn : 1 < n) : residue n (-1) = -(⟨1,hn⟩ : Fin n) := by
  apply Fin.ext
  rw [Fin.val_neg']
  change ((-1:ℤ) : ZMod n).val = (n-1)%n
  rw [Nat.mod_eq_of_lt (by omega),Int.cast_neg,Int.cast_one]
  cases n with
  | zero => omega
  | succ m => exact ZMod.val_neg_one m

theorem minus_phase (hn : 1 < n) :
    Fractional.root n ^ (-(⟨1,hn⟩ : Fin n)).val = (Fractional.root n)⁻¹ := by
  have pr := Fractional.primitive (NeZero.pos n)
  have h := Opposite.negative_power pr.pow_eq_one (⟨1,hn⟩ : Fin n)
  rw [show (⟨1,hn⟩ : Fin n).val = 1 from rfl,pow_one] at h
  exact mul_right_cancel₀ (pr.ne_zero (NeZero.ne n)) (h.trans (inv_mul_cancel₀ (pr.ne_zero (NeZero.ne n))).symm)

def projectTo (i j : Fin n) : (T.rows i).X.carrier →ₗ[ℂ] T.cell j i :=
  (projects (T.rows i).R n (Fractional.root n ^ j.val)).codRestrict _
    (fun x => Opposite.in_cell (T.rows i).law.row j x)

def insertRow (d : ℤ × ℤ) {i j : Fin n} (hi : residue n d.1 = i) (hj : residue n d.2 = j) :
    (T.rows i).X.carrier →ₗ[ℂ] Room T :=
  (place T d hi hj).comp (projectTo T i j)

theorem insert_eq (d : ℤ × ℤ) {i j : Fin n} (hi : residue n d.1 = i) (hj : residue n d.2 = j)
    (x) (hx : x ∈ T.cell j i) :
    insertRow T d hi hj x = place T d hi hj ⟨x,hx⟩ := by
  have nz := pow_ne_zero j.val ((Fractional.primitive T.pos).ne_zero T.pos.ne')
  exact congrArg (place T d hi hj) (Subtype.ext (keeps T.pos nz (End.mem_eigenspace_iff.mp hx)))

theorem insert_action (hn : 1 < n) (d : ℤ × ℤ) {i j : Fin n}
    (hi : residue n d.1 = i) (hj : residue n d.2 = j)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (k : ℤ) (x) (hx : x ∈ T.cell j i) :
    insertRow T d hi hj ((T.rows i).X.twist.YM u.val (k*n) x) =
      fixedMode T u k (insertRow T d hi hj x) := by
  have m := fixed_piece (pos := T.pos) (T.rows i).law.row u k hx
  change mode (restrictedY (T.rows i).X u) k x ∈ T.cell j i at m
  rw [restricted_mode] at m
  rw [insert_eq T d hi hj _ m,insert_eq T d hi hj _ hx,(place_exact T hn d hi hj).2.2]
  apply congrArg (place T d hi hj)
  apply Subtype.ext
  change _ = mode (restrictedY (T.rows i).X u) k x
  rw [restricted_mode]

theorem insert_peak (hn : 1 < n) (d : ℤ × ℤ) {i j : Fin n}
    (hi : residue n d.1 = i) (hj : residue n d.2 = j) (x) :
    AtCharge T d (insertRow T d hi hj x) :=
  ((place_exact T hn d hi hj).2.1 _).mpr ⟨projectTo T i j x,rfl⟩

#print axioms insert_action
#print axioms insert_peak
end MonsterRoute.Oscillators
end
