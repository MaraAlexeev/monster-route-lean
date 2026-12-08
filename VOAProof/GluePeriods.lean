import CocycleDescent
import IsotropicLabels

/-! Apply scalar normalization to the actual finite gluing subgroup
and, separately, to a cyclic extension of any positive order. -/
namespace MonsterRoute.Gluing
open Reflection
variable {n : ℕ} {H : Type*} [AddCommGroup H]

def rectangle (a b : ℤ) : Grid →+ Grid where
  toFun x := (a*x.1,b*x.2)
  map_zero' := by simp
  map_add' := by simp [mul_add]

theorem rect_inj {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (rectangle a b) := by
  intro x y t
  exact Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst t))
    (mul_left_cancel₀ hb (congrArg Prod.snd t))

def toGlue (n : ℕ) : Grid →+ glue n := (winding n).rangeRestrict

private theorem zero_iff (x y : ℤ) (hn : 1 < n) :
    toGlue n (x,y) = 0 ↔ (n:ℤ) ∣ x ∧ 2*(n:ℤ) ∣ y := by
  rw [Subtype.ext_iff]
  change label n (2*x-y) (factor n*y) x (y-x) = 0 ↔ _
  have nz : (factor n : ℤ) ≠ 0 := by unfold factor; omega
  simp only [label,Prod.mk_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · rintro ⟨_,hy,hx,_⟩
    obtain ⟨b,hb⟩ := hy
    exact ⟨hx,b,mul_left_cancel₀ nz (by rw [hb]; ring)⟩
  rintro ⟨⟨a,rfl⟩,b,rfl⟩
  exact ⟨⟨a-b,by ring⟩,⟨b,by ring⟩,dvd_mul_right _ _,⟨2*b-a,by ring⟩⟩

def gluePeriods (hn : 1 < n) : Periods (toGlue n) where
  onto := (winding n).rangeRestrict_surjective
  K := rectangle n (2*(n:ℤ))
  inj := rect_inj (by omega) (by omega)
  zero x := (zero_iff _ _ hn).mpr ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  exact := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨a,rfl⟩,b,rfl⟩ := (zero_iff x y hn).mp h
    exact ⟨(a,b),rfl⟩

def toCycle (n : ℕ) : Grid →+ ZMod n where
  toFun x := x.1
  map_zero' := by simp
  map_add' := by simp

def cyclePeriods (hn : 0 < n) : Periods (toCycle n) where
  onto := by
    intro x
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
    exact ⟨(a,0),ha⟩
  K := rectangle n 1
  inj := rect_inj (by omega) one_ne_zero
  zero x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)
  exact := by
    rintro ⟨x,y⟩ h
    obtain ⟨a,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp h
    exact ⟨(a,y),Prod.ext rfl (one_mul y)⟩

theorem normalize_glue (hn : 1 < n) (P : Cocycle (glue n) H) (d : ∀ x, P.O x x = 0) :
    Nonempty P.Solution := P.normalize (gluePeriods hn) d

theorem normalize_cycle (hn : 0 < n) (P : Cocycle (ZMod n) H) (d : ∀ x, P.O x x = 0) :
    Nonempty P.Solution := P.normalize (cyclePeriods hn) d

#print axioms normalize_glue
#print axioms normalize_cycle
end MonsterRoute.Gluing
