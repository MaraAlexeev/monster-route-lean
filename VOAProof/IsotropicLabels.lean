import TwoCircles

/-! The actual finite subgroup of the four discriminant groups.
Integrality holds for arbitrary representatives of all four labels. -/
namespace MonsterRoute.Reflection
def factor (n : ℕ) := 4*n-1
abbrev Labels (n : ℕ) :=
  ZMod (2*n) × ZMod (2*n*factor n) × ZMod n × ZMod n

def label (n : ℕ) (p q i j : ℤ) : Labels n := (p,q,i,j)

def winding (n : ℕ) : ℤ × ℤ →+ Labels n where
  toFun z := label n (2*z.1-z.2) (factor n*z.2) z.1 (z.2-z.1)
  map_zero' := by simp [label]
  map_add' := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    simp [label,Prod.ext_iff]
    constructor
    · ring
    constructor <;> ring

def glue (n : ℕ) : AddSubgroup (Labels n) := (winding n).range

private theorem lift_coord {d : ℕ} {x y : ℤ} (h : (x : ZMod d) = y) :
    ∃ k : ℤ, y = x+d*k := by
  have m : (d:ℤ) ∣ y-x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨k,hk⟩ := m
  exact ⟨k,by rw [← hk]; ring⟩

variable {n : ℕ}

private theorem lift_label {p q i j : ℤ} (h : label n p q i j ∈ glue n) :
    ∃ x y l k a b : ℤ, p = 2*x-y+2*n*l ∧ q = factor n*y+2*n*factor n*k ∧
      i = x+n*a ∧ j = y-x+n*b := by
  obtain ⟨⟨x,y⟩,e⟩ := h
  change label n (2*x-y) (factor n*y) x (y-x) = label n p q i j at e
  simp only [label,Prod.mk.injEq] at e
  obtain ⟨l,hl⟩ := lift_coord e.1
  obtain ⟨k,hk⟩ := lift_coord e.2.1
  obtain ⟨a,ha⟩ := lift_coord e.2.2.1
  obtain ⟨b,hb⟩ := lift_coord e.2.2.2
  exact ⟨x,y,l,k,a,b,by simpa using hl,by simpa using hk,ha,hb⟩

theorem glue_isotropic (pos : 1 < n) {p q i j : ℤ} (h : label n p q i j ∈ glue n) :
    ∃ z : ℤ, (p:ℚ)^2/(4*n) + (q:ℚ)^2/(4*n*factor n) + (i:ℚ)*j/n = z := by
  obtain ⟨x,y,l,k,a,b,rfl,rfl,rfl,rfl⟩ := lift_label h
  refine ⟨y^2+l*(2*x-y)+n*l^2+factor n*k*y+n*factor n*k^2+
    x*b+a*(y-x)+n*a*b,?_⟩
  have hn : (1:ℚ) < n := by exact_mod_cast pos
  have hp : (0:ℚ) < n := by linarith
  have fm : (factor n:ℚ) = 4*n-1 := by
    unfold factor
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  push_cast
  rw [fm]
  have t := shifted_value n hn x y l k
  have e : ((x:ℚ)+n*a)*(y-x+n*b)/n = x*(y-x)/(n:ℚ)+x*b+a*(y-x)+n*a*b := by
    field_simp
    ring
  rw [e]
  linear_combination t

/-- An exact charge pair determines the two orbifold labels uniquely,
and those labels always occur. -/
theorem glue_selects (pos : 1 < n) (i j : ℤ) (a b : ZMod n) :
    (((i-j:ℤ) : ZMod (2*n)), ((factor n*(i+j):ℤ) : ZMod (2*n*factor n)),a,b) ∈ glue n ↔
      a = (i : ZMod n) ∧ b = (j : ZMod n) := by
  constructor
  · rintro ⟨⟨x,y⟩,e⟩
    change label n (2*x-y) (factor n*y) x (y-x) = _ at e
    simp only [label,Prod.mk.injEq] at e
    obtain ⟨l,hl⟩ := lift_coord e.1
    obtain ⟨k,hk⟩ := lift_coord e.2.1
    have fm : (factor n:ℤ) = 4*n-1 := by
      unfold factor
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    push_cast at hl hk
    rw [fm] at hk
    obtain ⟨u,v⟩ := selects n x y l k i j (by exact_mod_cast pos) hl.symm hk.symm
    rw [← e.2.2.1,← e.2.2.2]
    exact ⟨sub_eq_zero.mp (by rw [← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr u),
      sub_eq_zero.mp (by rw [← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr v)⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨(i,i+j),?_⟩
  change label n (2*i-(i+j)) _ i (i+j-i) = _
  rw [show 2*i-(i+j) = i-j by ring,show i+j-i=j by ring]
  rfl

#print axioms glue_isotropic
#print axioms glue_selects
end MonsterRoute.Reflection
