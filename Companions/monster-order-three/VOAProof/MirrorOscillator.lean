import OscillatorSpace
import Mathlib.Logic.Equiv.Nat
import Mathlib.Data.ZMod.Basic

/-! A rank-one oscillator criterion. Reuse the checked polynomial
oscillators by numbering their letters by the positive integers. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open Module DirectSum Oscillators
set_option maxHeartbeats 2100000
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def TopAt (H : ℤ → End ℂ M) (c : ℂ) (x : M) : Prop :=
  ∀ i : ℤ, 0 ≤ i → H i x = (if i = 0 then c else 0) • x

/-- In the coset tB + ⟨A⟩ the label j and an exact integer charge p
are admissible precisely when p = t + 2q for a unique integer q lifting j.
Cancel the factor two over the integers before reducing modulo n. -/
theorem admissible (n : ℕ) [NeZero n] (t p : ℤ) (j : ZMod n) :
    (2*(n:ℤ)) ∣ p-(t+2*(j.val:ℤ)) ↔ ∃! q : ℤ, (q : ZMod n) = j ∧ p = t+2*q := by
  constructor
  · rintro ⟨k,e⟩
    refine ⟨(j.val:ℤ)+n*k,⟨by push_cast;simp,by linear_combination e⟩,?_⟩
    intro q h
    have eq : p = t+2*((j.val:ℤ)+n*k) := by linear_combination e
    omega
  · rintro ⟨q,⟨h,rfl⟩,_⟩
    have d : (n:ℤ) ∣ q-j.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp [h])
    rw [show t+2*q-(t+2*(j.val:ℤ))=2*(q-j.val) by ring]
    exact mul_dvd_mul_left _ d

def frequency (i : Letter) : ℕ := Equiv.boolProdNatEquivNat i + 1

theorem frequency_pos (i : Letter) : 0 < frequency i := Nat.succ_pos _

theorem frequency_all (k : ℤ) (h : 0 < k) : ∃ i, (frequency i : ℤ) = k := by
  obtain ⟨i,e⟩ := Equiv.boolProdNatEquivNat.surjective (k-1).toNat
  exact ⟨i,by unfold frequency; rw [e];omega⟩

variable (V : ℤ → Type) [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]

abbrev Strip := ⨁ q, Space (V q)

def groundPut (q : ℤ) : V q →ₗ[ℂ] Strip V := (lof ℂ _ (fun j => Space (V j)) q).comp ground

theorem same_ground (q : ℤ) (v : V q) : groundPut V q v q = ground v :=
  DirectSum.lof_apply ℂ q _

theorem other_ground {q r : ℤ} (h : q ≠ r) (v : V q) : groundPut V q v r = 0 := by
  change component ℂ _ (fun j => Space (V j)) r (lof ℂ _ _ q (ground v)) = 0
  rw [component.of,dite_eq_right h]

theorem ground_inj (q : ℤ) : Function.Injective (groundPut V q) := by
  have e (v : V q) : groundPut V q v q 0 = v := by rw [same_ground];simp [ground]
  exact fun x y h => by rw [← e x,h,e]

def exactCharge (t q : ℤ) : ℂ := ((t+2*q:ℤ):ℂ)

/-- The part of a lattice coset decomposition needed below. The variables use a unit boson. Positive mode k acts by k times
the charge normalization times the corresponding partial derivative. -/
structure StripModel (n : ℕ) (t : ℤ) (H : ℤ → End ℂ M) where
  scale : ℂ
  scale_sq : scale*scale = 2*(n:ℂ)
  split : M ≃ₗ[ℂ] Strip V
  zero : ∀ q x, split (H 0 x) q = exactCharge t q • split x q
  pos : ∀ q i x, split (H (frequency i) x) q =
    (scale*(frequency i:ℂ)) • erase i (split x q)

namespace StripModel
variable {V} {n : ℕ} [NeZero n] {t : ℤ} {H : ℤ → End ℂ M}
    (D : StripModel V n t H)

def put (q : ℤ) : V q →ₗ[ℂ] M := D.split.symm.toLinearMap.comp (groundPut V q)

omit [NeZero n] in
theorem inj (q : ℤ) : Function.Injective (D.put q) :=
  D.split.symm.injective.comp (ground_inj V q)

omit [NeZero n] in
theorem read_put (q : ℤ) (v : V q) : D.split (D.put q v) = groundPut V q v :=
  D.split.apply_symm_apply _

theorem exact_top (q : ℤ) (x : M) :
    TopAt H (exactCharge t q) x ↔ x ∈ LinearMap.range (D.put q) := by
  constructor
  · intro h
    refine ⟨D.split x q 0,D.split.injective ?_⟩
    rw [D.read_put]
    apply DFinsupp.ext
    intro r
    by_cases e : q = r
    · subst r
      rw [same_ground]
      symm
      apply (highest _).mp
      intro i
      have p := frequency_pos i
      have a := D.pos q i x
      rw [h _ (by omega),ite_eq_right (by omega),zero_smul,map_zero] at a
      have ns : D.scale ≠ 0 := by
        intro z
        have e := D.scale_sq
        rw [z,zero_mul] at e
        exact mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0) e.symm
      have nz : D.scale*(frequency i:ℂ) ≠ 0 := mul_ne_zero ns (by exact_mod_cast p.ne')
      exact (smul_eq_zero.mp a.symm).resolve_left nz
    rw [other_ground V e]
    symm
    by_contra ne
    have a := D.zero r x
    rw [h _ le_rfl,ite_eq_left rfl,map_smul,DFinsupp.smul_apply] at a
    have eq := smul_left_injective ℂ ne a
    have z : t+2*q = t+2*r := by unfold exactCharge at eq;exact_mod_cast eq
    omega
  · rintro ⟨v,rfl⟩ k hk
    apply D.split.injective
    apply DFinsupp.ext
    intro r
    rcases eq_or_lt_of_le hk with e|p
    · subst k
      rw [D.zero,map_smul,DFinsupp.smul_apply,D.read_put,ite_eq_left rfl]
      by_cases b : q = r
      · subst r;rfl
      rw [other_ground V b,smul_zero,smul_zero]
    obtain ⟨i,rfl⟩ := frequency_all k p
    rw [D.pos,ite_eq_right p.ne',zero_smul,map_zero,D.read_put]
    by_cases b : q = r
    · subst r
      rw [same_ground,(highest (ground v)).mpr (by simp [ground]) i,smul_zero]
      rfl
    rw [other_ground V b,map_zero,smul_zero]
    rfl

omit [NeZero n] in
include D in
theorem by_charge (P : M → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (single : ∀ x (c : ℂ), H 0 x = c • x → P x) (x : M) : P x := by
  rw [← D.split.symm_apply_apply x]
  generalize D.split x = v
  induction v using DirectSum.induction_on with
  | zero => simpa using zero
  | add a b ha hb => rw [map_add];exact add _ _ ha hb
  | of q y =>
    apply single _ (exactCharge t q)
    apply D.split.injective
    apply DFinsupp.ext
    intro r
    rw [D.zero,map_smul,DFinsupp.smul_apply,D.split.apply_symm_apply]
    by_cases b : q = r
    · subst r;rfl
    have off : (DirectSum.of (fun j => Space (V j)) q y) r = 0 := by
      change component ℂ _ (fun j => Space (V j)) r (lof ℂ _ _ q y) = 0
      rw [component.of,dite_eq_right b]
    rw [off,smul_zero,smul_zero]

end StripModel
#print axioms admissible
#print axioms StripModel.exact_top
end MonsterRoute.Reflection.Single
end
