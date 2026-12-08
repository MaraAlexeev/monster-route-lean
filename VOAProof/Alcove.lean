import Route
import Powers
import Mathlib.Tactic.LinearCombination

/-! A regular E8 torus shift of denominator n forces n ≥ 30.
Minimize ‖30x − ρ‖² over regular representatives. Reflection in a simple
root excludes a negative simple pairing. Translation by n times the highest
root excludes a highest pairing above n. Regularity excludes both walls.
This proves existence of labels for the bound, without classifying conjugacy. -/
noncomputable section
namespace MonsterRoute.Alcove
open VOA.CartanLattices
abbrev E := Fin 8 → ℤ
abbrev B : E →ₗ[ℤ] E →ₗ[ℤ] ℤ := e8.form
theorem sym (x y : E) : B x y = B y x := e8.isSymm.eq _ _

def simple (i : Fin 8) : E := fun j => if j = i then 1 else 0
def rho : E := ![46,68,91,135,110,84,57,29]
def high : E := ![2,3,4,6,5,4,3,2]
theorem evalB (u v : E) : B u v =
    ∑ i, u i * ∑ j, CartanMatrix.E 8 i j * v j := by
  change Matrix.toBilin' (CartanMatrix.E 8) u v = _
  simp [Matrix.toBilin'_apply, Finset.mul_sum, mul_assoc]

theorem data_simple (i : Fin 8) :
    B (simple i) (simple i) = 2 ∧ B rho (simple i) = 1 := by
  rw [evalB,evalB]
  fin_cases i <;> decide

theorem data_high : B high high = 2 ∧ B rho high = 29 := by
  rw [evalB,evalB]
  decide

theorem marks (x : E) : B x high =
    2 * B x (simple 0) + 3 * B x (simple 1) + 4 * B x (simple 2) +
    6 * B x (simple 3) + 5 * B x (simple 4) + 4 * B x (simple 5) +
    3 * B x (simple 6) + 2 * B x (simple 7) := by
  have h : high = (2:ℤ) • simple 0 + (3:ℤ) • simple 1 + (4:ℤ) • simple 2 +
      (6:ℤ) • simple 3 + (5:ℤ) • simple 4 + (4:ℤ) • simple 5 +
      (3:ℤ) • simple 6 + (2:ℤ) • simple 7 := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  simp only [map_add,map_smul,smul_eq_mul]

def Regular (n : ℕ) (x : E) := ∀ a : E, B a a = 2 → ¬ (n : ℤ) ∣ B x a

theorem expand (v a : E) (t : ℤ) (ha : B a a = 2) :
    B (v - t • a) (v - t • a) = B v v - 2*t*B v a + 2*t^2 := by
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    ha,sym a v]
  ring

theorem reflect {n : ℕ} {x a : E} (r : Regular n x) (ha : B a a = 2) :
    Regular n (x - B x a • a) := by
  intro b hb
  have h := r (b - B b a • a) (by rw [expand _ _ _ ha,hb]; ring)
  rw [map_sub,map_smul,smul_eq_mul] at h
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sym a b,
      mul_comm (B x a)]
  exact h

theorem translate {n : ℕ} {x : E} (r : Regular n x) (a : E) :
    Regular n (x - (n:ℤ) • a) := by
  intro b hb hd
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hd
  exact r b hb ((dvd_sub_left (dvd_mul_right (n:ℤ) (B a b))).mp hd)

def cost (x : E) := B ((30:ℤ) • x - rho) ((30:ℤ) • x - rho)

theorem diff (x a : E) (t : ℤ) (ha : B a a = 2) :
    cost (x - t • a) = cost x - 60*t*(30*B x a - B rho a - 30*t) := by
  have eq : (30:ℤ) • (x - t • a) - rho = (30:ℤ) • x - rho - (30*t) • a := by
    rw [smul_sub,smul_smul]; abel
  unfold cost
  rw [eq, expand _ _ _ ha]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem minimum {n : ℕ} (ex : ∃ x, Regular n x) :
    ∃ x, Regular n x ∧ ∀ y, Regular n y → cost x ≤ cost y := by
  classical
  have p : ∃ k : ℕ, ∃ x, Regular n x ∧ (cost x).toNat = k := by
    obtain ⟨x,h⟩ := ex
    exact ⟨_,x,h,rfl⟩
  obtain ⟨x,h,hx⟩ := Nat.find_spec p
  refine ⟨x,h,fun y hy => ?_⟩
  have t := Nat.find_min' p (show ∃ z, Regular n z ∧ (cost z).toNat = (cost y).toNat from ⟨y,hy,rfl⟩)
  have nonneg : 0 ≤ cost y := nonneg_E8 _
  omega

theorem labels {n : ℕ} (pos : 0 < n) (ex : ∃ x, Regular n x) :
    ∃ a : Route.Labels, Route.period a = n := by
  obtain ⟨x,r,min⟩ := minimum ex
  have hp (i : Fin 8) : 0 < B x (simple i) := by
    obtain ⟨h,e⟩ := data_simple i
    have t := min _ (reflect r h)
    rw [diff _ _ _ h,e] at t
    have ne : B x (simple i) ≠ 0 := fun z => r _ h (z.symm ▸ dvd_zero _)
    have : 0 ≤ B x (simple i) := by linarith only [t]
    omega
  have hi : B x high < (n:ℤ) := by
    obtain ⟨h,e⟩ := data_high
    have t := min _ (translate r high)
    rw [diff _ _ _ h,e] at t
    have ne : B x high ≠ (n:ℤ) := fun z => r _ h (z.symm ▸ dvd_refl _)
    have pn : 0 < (n:ℤ) := by omega
    by_contra! bad
    have : 0 < 60*(n:ℤ)*(30*B x high - 29 - 30*(n:ℤ)) :=
      mul_pos (by positivity) (by omega)
    linarith
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  refine ⟨⟨((n:ℤ) - B x high).toNat, (B x (simple 0)).toNat, (B x (simple 1)).toNat,
    (B x (simple 2)).toNat, (B x (simple 3)).toNat, (B x (simple 4)).toNat,
    (B x (simple 5)).toNat, (B x (simple 6)).toNat, (B x (simple 7)).toNat,
    by omega⟩, ?_⟩
  have := marks x
  simp only [Route.period]
  omega

theorem bound {n : ℕ} (pos : 0 < n) (ex : ∃ x, Regular n x) : 30 ≤ n := by
  obtain ⟨a,rfl⟩ := labels pos ex
  exact (Route.regular_bound a).1

#print axioms labels
#print axioms bound
end MonsterRoute.Alcove
