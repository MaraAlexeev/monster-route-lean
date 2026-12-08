import ShellPerfect

/-! The coordinate image is its own dual for the dot product divided
by eight. This gives all the elementary coordinate moves and lets us
normalize the odd coset without choosing a binary code in advance. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing.Axes
open scoped Matrix
variable {L : Lat} (a : Axes L) (geo : Frame.Geometry L)
abbrev ZV := E → ℤ
def Contains (z : ZV) := ∃ x, a.coord x = z
def Normal := a.Contains Leech.uVec

theorem axis_coord (i j) : a.coord (a.e i) j = if j = i then 8 else 0 := a.gram j i

include geo in
theorem criterion (z : ZV) : a.Contains z ↔ ∀ x, (8:ℤ) ∣ z ⬝ᵥ a.coord x := by
  constructor
  · rintro ⟨y,rfl⟩ x
    exact ⟨_,a.dot geo y x⟩
  intro div
  let f : L.carrier →+ ℤ :=
    { toFun := fun x => (z ⬝ᵥ a.coord x)/8
      map_zero' := by simp
      map_add' := by
        intro x y
        have h := Int.ediv_mul_cancel (div (x+y))
        rw [map_add,dotProduct_add] at h ⊢
        have p := Int.ediv_mul_cancel (div x)
        have q := Int.ediv_mul_cancel (div y)
        omega }
  obtain ⟨y,rep⟩ := shell_perfect geo f.toIntLinearMap
  refine ⟨y,funext fun i => ?_⟩
  have t := rep (a.e i)
  rw [L.isSymm.eq] at t
  change a.coord y i = (z ⬝ᵥ a.coord (a.e i))/8 at t
  simpa [dotProduct,axis_coord,mul_ite] using t

include geo in
theorem odd_exists : ∃ x, ¬ (2:ℤ) ∣ a.coord x 0 := by
  by_contra! all
  let z : ZV := fun i => if i = 0 then 4 else 0
  obtain ⟨x,h⟩ := (a.criterion geo z).mpr (by
    intro y
    obtain ⟨k,hk⟩ := all y
    refine ⟨k,?_⟩
    simp [z,dotProduct,ite_mul,hk]; ring)
  have t := a.dot geo x x
  rw [h] at t
  have u : (∑ i, z i * z i) = 16 := by simp [z,ite_mul]
  rw [u] at t
  have ne : x ≠ 0 := fun e => by simp [e] at t
  have m := geo.2.2.2.1 x ne
  omega

include geo in
theorem four_even (d : ZV) (h : (2:ℤ) ∣ ∑ i, d i) :
    a.Contains ((4:ℤ) • d) := by
  apply (a.criterion geo _).mpr
  intro x
  have even : (2:ℤ) ∣ ∑ i, d i * a.coord x i := by
    have k : (2:ℤ) ∣ ∑ i, d i * (a.coord x 0 - a.coord x i) :=
      Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (a.parity x i)) _)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at k
    have t := dvd_mul_of_dvd_left h (a.coord x 0)
    exact (dvd_sub_right t).mp k
  obtain ⟨k,hk⟩ := even
  refine ⟨k,?_⟩
  rw [smul_dotProduct,smul_eq_mul,dotProduct,hk]
  ring

/-- Change the signs of any subset of axes. -/
def signs (p : E → Prop) [DecidablePred p] : Axes L where
  e i := if p i then a.e i else -a.e i
  gram := by
    intro i j
    by_cases h : i = j
    · subst j; split <;> simp [a.gram]
    split_ifs <;> simp [a.gram,h]
  common := by
    intro i
    obtain ⟨x,h⟩ := a.common i
    split_ifs
    · exact ⟨x,h⟩
    · exact ⟨x-a.e 0,by rw [h,smul_sub,two_smul ℤ (a.e 0)]; abel⟩
    · exact ⟨a.e 0-x,by rw [h,smul_sub,two_smul ℤ (a.e 0)]; abel⟩
    · exact ⟨-x,by rw [h,smul_neg]; abel⟩

theorem signs_coord (p : E → Prop) [DecidablePred p] (x i) :
    (a.signs p).coord x i = if p i then a.coord x i else -a.coord x i := by
  change L.form (if p i then a.e i else -a.e i) x = _
  split <;> simp [coord]

include a geo in
theorem normalized : ∃ b : Axes L, b.Normal := by
  obtain ⟨x,odd⟩ := a.odd_exists geo
  let p := fun i => a.coord x i % 4 = 1
  let b := a.signs p
  have mod4 (i) : ∃ k : ℤ, b.coord x i = 1 + 4*k := by
    have par := a.parity x i
    unfold Int.ModEq at par
    simp only [b,signs_coord,p]
    split
    · exact ⟨(a.coord x i - 1) / 4,by omega⟩
    · exact ⟨(-a.coord x i - 1) / 4,by omega⟩
  choose k hk using mod4
  have oddSum : (2:ℤ) ∣ (∑ i, k i) - 1 := by
    obtain ⟨m,hm⟩ := geo.2.1 x
    have t := b.dot geo x x
    rw [hm] at t
    have e : ∑ i, b.coord x i * b.coord x i =
        24 + 8 * (∑ i, k i) + 16 * ∑ i, (k i)^2 := by
      calc
        _ = ∑ i, (1 + 8*k i + 16*(k i)^2) :=
          Finset.sum_congr rfl fun i _ => by rw [hk]; ring
        _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,E]
    omega
  let d := fun i : E => k i - if i = 0 then 1 else 0
  obtain ⟨y,hy⟩ := b.four_even geo d (by simpa [d,Finset.sum_sub_distrib] using oddSum)
  refine ⟨b,x-y,?_⟩
  rw [map_sub,hy]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d,hk,Leech.uVec]
  split <;> ring

#print axioms criterion
#print axioms normalized
end MonsterRoute.Canonical.Kissing.Axes
