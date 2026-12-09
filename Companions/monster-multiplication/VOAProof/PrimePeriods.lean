import PrimeGrid
import GluePeriods

/-! Normalize a projective exchange law on a divisor subgroup.
The two independent integral periods also handle noncyclic boxes. -/
namespace MonsterRoute.Canonical.Subdivision
open Gluing
variable {n d : ℕ}

def toBox (n d : ℕ) : Grid →+ (H n d) where
  toFun x := ⟨((d:ZMod n)*x.1,((n/d:ℕ):ZMod n)*x.2),
    ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [mul_add])

theorem ontoBox : Function.Surjective (toBox n d) := by
  rintro ⟨a,ha⟩
  obtain ⟨⟨x,hx⟩,y,hy⟩ := mem_H.mp ha
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(u,v),Subtype.ext (Prod.ext hx.symm hy.symm)⟩

variable [NeZero n]

private theorem factor_zero {e : ℕ} (h : d * e = n) (x : ℤ) :
    (d:ZMod n)*x = 0 ↔ (e:ℤ) ∣ x := by
  have dn : d ≠ 0 := fun z => NeZero.ne n (by rw [← h,z,zero_mul])
  have dn' : (d:ℤ) ≠ 0 := by exact_mod_cast dn
  have eq : (d:ℤ)*e = n := by exact_mod_cast h
  have cast : (((d:ℤ)*x:ℤ):ZMod n) = (d:ZMod n)*x := by simp
  rw [← cast,ZMod.intCast_zmod_eq_zero_iff_dvd,← eq]
  exact mul_dvd_mul_iff_left dn'

theorem box_zero (hd : d ∣ n) (x : Grid) :
    toBox n d x = 0 ↔ ((n/d:ℕ):ℤ) ∣ x.1 ∧ (d:ℤ) ∣ x.2 := by
  rw [Subtype.ext_iff]
  change ((d:ZMod n)*x.1,((n/d:ℕ):ZMod n)*x.2) = 0 ↔ _
  rw [Prod.mk_eq_zero,factor_zero (Nat.mul_div_cancel' hd),factor_zero (Nat.div_mul_cancel hd)]

def boxPeriods (hd : d ∣ n) : Periods (toBox n d) where
  onto := ontoBox
  K := rectangle (n/d:ℕ) d
  inj := by
    have h := Nat.div_mul_cancel hd
    have dn : d ≠ 0 := fun z => NeZero.ne n (by rw [← h,z,mul_zero])
    have qn : n/d ≠ 0 := fun z => NeZero.ne n (by rw [← h,z,zero_mul])
    exact rect_inj (by exact_mod_cast qn) (by exact_mod_cast dn)
  zero x := (box_zero hd _).mpr ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  exact := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨a,hx⟩,b,hy⟩ := (box_zero hd _).mp h
    exact ⟨(a,b),Prod.ext hx.symm hy.symm⟩

theorem normalize_box {A : Type*} [AddCommGroup A] (hd : d ∣ n)
    (P : Cocycle (H n d) A) (diag : ∀ i, P.O i i = 0) :
    Nonempty P.Solution := P.normalize (boxPeriods hd) diag

#print axioms normalize_box
end MonsterRoute.Canonical.Subdivision
