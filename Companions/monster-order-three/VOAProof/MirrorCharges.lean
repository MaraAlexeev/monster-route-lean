import MirrorOscillator

/-! Check the isotropic subgroup and the ordinary coset in the
discriminant group, using integer representatives throughout. -/
namespace MonsterRoute.Reflection.Single
set_option maxHeartbeats 1000000
variable (n : ℕ)

abbrev Triple := (ZMod n × ZMod n) × ZMod (2*n)

def tag (t q : ℤ) : Triple n :=
  (((t:ZMod n)+(q:ZMod n),-(q:ZMod n)),((t+2*q:ℤ):ZMod (2*n)))

theorem tag_add (t q s r : ℤ) :
    tag n (t+s) (q+r) = tag n t q + tag n s r := by
  simp only [tag,Int.cast_add,Int.cast_mul,Prod.mk_add_mk]
  ext <;> simp <;> ring

theorem tag_eq (t q r : ℤ) :
    tag n t q = tag n t r ↔ (q:ZMod n) = (r:ZMod n) := by
  constructor
  · intro h
    exact neg_injective (congrArg (fun p : Triple n => p.1.2) h)
  intro h
  have e : (n:ℤ) ∣ q-r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [h])
  have d : ((2*n:ℕ):ℤ) ∣ (t+2*q)-(t+2*r) := by
    rw [show (t+2*q)-(t+2*r) = 2*(q-r) by ring]
    push_cast
    exact mul_dvd_mul_left _ e
  have c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  rw [Int.cast_sub,sub_eq_zero] at c
  unfold tag
  rw [h,c]

theorem tag_period (q : ℤ) : tag n 0 q = 0 ↔ (n:ℤ) ∣ q := by
  have e : tag n 0 0 = 0 := by simp [tag]
  rw [← e,tag_eq,Int.cast_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Four n times the discriminant norm on integer representatives. -/
def numerator (i j p : ℤ) : ℤ := 4*i*j + p^2

theorem residue_lifts (i j p a b c : ℤ) :
    4*(n:ℤ) ∣ numerator (i+n*a) (j+n*b) (p+2*n*c) - numerator i j p :=
  ⟨i*b+a*j+n*a*b+p*c+n*c^2,by unfold numerator;ring⟩

/-- t = 0 gives isotropy. For t = 1 the constant value is the
norm of B, proving orthogonality to every element of the subgroup. -/
theorem tag_norm (t q : ℤ) : numerator (t+q) (-q) (t+2*q) = t^2 := by
  unfold numerator
  ring

#print axioms tag_period
#print axioms residue_lifts
#print axioms tag_norm
end MonsterRoute.Reflection.Single
