import AxisCoordinates
import ShortGeneration

/-! Unimodularity from just the first three shell moments. A shortest
representative of a nonzero dual coset would force an impossible
congruence modulo five. The frame clears denominators by eight. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
variable {L : Lat} (S : System L)

private theorem impossible (z : L.carrier) (nz : z ≠ 0)
    (small : ∀ i, ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ L.form (S.v i) z = 8*k) : False := by
  have rel : S.M z 6 - 320 * S.M z 4 + 16384 * S.M z 2 = 0 := by
    simp only [System.M,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨k,lo,hi,e⟩ := small i
    rw [B,e]
    interval_cases k <;> norm_num
  obtain ⟨a,b,c,_⟩ := S.moments z
  rw [a,b,c,Q,B] at rel
  let n := L.form z z
  have pos : (n:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (S.geo.2.2.1 _ nz).ne'
  have eq : (15:ℚ)*(n:ℚ)^2 - 6720*(n:ℚ) + 745472 = 0 := by
    apply mul_left_cancel₀ pos
    dsimp only [n]
    linear_combination rel/360
  have e : 15*n^2 - 6720*n + 745472 = 0 := by exact_mod_cast eq
  have h : (5:ℤ) ∣ 745472 := ⟨1344*n - 3*n^2,by linear_combination e⟩
  exact (by decide : ¬ (5:ℤ) ∣ 745472) h

include S in
theorem divisible_eight (z : L.carrier) (div : ∀ x, 8 ∣ L.form x z) :
    ∃ y, z = (8:ℤ) • y := by
  let w := fun y => z - (8:ℤ) • y
  let P := fun n : ℤ => ∃ y, L.form (w y) (w y) = n
  obtain ⟨_,⟨y,rfl⟩,low⟩ := Int.exists_least_of_bdd (P := P) (by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    by_cases e : w x = 0
    · simp [e]
    exact (S.geo.2.2.1 _ e).le) ⟨_,0,rfl⟩
  refine ⟨y,sub_eq_zero.mp ?_⟩
  by_contra ne
  apply impossible S (w y) ne
  intro i
  obtain ⟨k,hk⟩ := div (S.v i)
  have e : L.form (S.v i) (w y) = 8 * (k - L.form (S.v i) y) := by
    rw [show w y = z - (8:ℤ) • y from rfl,map_sub,map_smul,smul_eq_mul,hk]
    ring
  have a := low _ ⟨y+S.v i,rfl⟩
  have b := low _ ⟨y-S.v i,rfl⟩
  have plus : w (y+S.v i) = w y - (8:ℤ) • S.v i := by unfold w; rw [smul_add]; abel
  have minus : w (y-S.v i) = w y + (8:ℤ) • S.v i := by unfold w; rw [smul_sub]; abel
  rw [plus] at a
  rw [minus] at b
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,S.norm,L.isSymm.eq (w y) (S.v i)] at a b
  exact ⟨k - L.form (S.v i) y,by omega,by omega,e⟩

/-- Every integral linear functional is represented by a lattice vector. -/
theorem shell_perfect (geo : Frame.Geometry L) (f : L.carrier →ₗ[ℤ] ℤ) :
    ∃ y, ∀ x, L.form y x = f x := by
  obtain ⟨T⟩ := system_exists geo
  obtain ⟨a⟩ := axes_exist geo
  let z := ∑ i, f (a.e i) • a.e i
  have rep (x) : L.form x z = 8 * f x := by
    have t := congrArg f (a.expansion geo x)
    rw [map_sum,map_smul,smul_eq_mul] at t
    unfold z
    rw [map_sum,← t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,map_smul,smul_eq_mul,L.isSymm.eq x (a.e i)]
    exact mul_comm _ _
  obtain ⟨y,e⟩ := divisible_eight T z (fun x => ⟨_,rep x⟩)
  refine ⟨y,fun x => ?_⟩
  have t := rep x
  rw [e,map_smul,smul_eq_mul,L.isSymm.eq x y] at t
  omega

#print axioms divisible_eight
#print axioms shell_perfect
end MonsterRoute.Canonical.Kissing
