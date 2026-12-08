import OscillatorSpace
import IsotropicLabels

/-! The allowed exact momenta form a free rank-two group. Integer
coordinates remember both the row and column by simple reduction. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Reflection
set_option maxHeartbeats 1600000
variable {n : ℕ}

def first (d : ℤ × ℤ) := d.1-d.2
def second (n : ℕ) (d : ℤ × ℤ) := (factor n:ℤ)*(d.1+d.2)

theorem factor_pos (hn : 1 < n) : 0 < factor n := by unfold factor;omega

theorem exact_injective (hn : 1 < n) {d t : ℤ × ℤ}
    (p : first d = first t) (q : second n d = second n t) : d = t := by
  unfold first at p
  unfold second at q
  have h := mul_left_cancel₀ (show (factor n:ℤ) ≠ 0 by exact_mod_cast (factor_pos hn).ne') q
  exact Prod.ext (by omega) (by omega)

theorem exact_label (n : ℕ) (d : ℤ × ℤ) :
    label n (first d) (second n d) d.1 d.2 ∈ glue n := by
  refine ⟨(d.1,d.1+d.2),?_⟩
  change label n (2*d.1-(d.1+d.2)) _ d.1 (d.1+d.2-d.1) = _
  rw [show 2*d.1-(d.1+d.2) = first d by unfold first;ring,add_sub_cancel_left]
  rfl

private theorem period {k : ℕ} {x y : ℤ} (h : (x:ZMod k) = y) :
    ∃ z : ℤ, y = x+k*z := by
  have m : (k:ℤ) ∣ y-x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨z,hz⟩ := m
  exact ⟨z,by omega⟩

theorem exactly (hn : 1 < n) {p q i j : ℤ} :
    label n p q i j ∈ glue n ↔
      ∃! d, first d = p ∧ second n d = q ∧ (d.1:ZMod n) = i ∧ (d.2:ZMod n) = j := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    change label n (2*x-y) (factor n*y) x (y-x) = label n p q i j at h
    simp only [label,Prod.mk.injEq] at h
    obtain ⟨l,rfl⟩ := period h.1
    obtain ⟨k,rfl⟩ := period h.2.1
    let d := (x+(n:ℤ)*(l+k),y-x+(n:ℤ)*(k-l))
    have a : first d = 2*x-y+((2*n:ℕ):ℤ)*l := by unfold first d;push_cast;ring
    have b : second n d = factor n*y+((2*n*factor n:ℕ):ℤ)*k := by unfold second d;push_cast;ring
    refine ⟨d,⟨a,b,?_,?_⟩,fun t e => exact_injective hn (e.1.trans a.symm) (e.2.1.trans b.symm)⟩
    · rw [← h.2.2.1]
      simp [d]
    rw [← h.2.2.2]
    simp [d]
  rintro ⟨d,⟨rfl,rfl,a,b⟩,_⟩
  simpa only [label,a,b] using exact_label n d

def residue (n : ℕ) [NeZero n] (x : ℤ) : Fin n := ⟨(x:ZMod n).val,ZMod.val_lt _⟩

theorem residue_cast [NeZero n] (x : ℤ) : ((residue n x).val : ZMod n) = x :=
  ZMod.natCast_zmod_val _

theorem residue_label [NeZero n] (d : ℤ × ℤ) :
    label n (first d) (second n d) (residue n d.1).val (residue n d.2).val ∈ glue n := by
  simp only [label,Int.cast_natCast,residue_cast]
  exact exact_label n d

#print axioms exactly
#print axioms residue_label
end MonsterRoute.Oscillators
end
