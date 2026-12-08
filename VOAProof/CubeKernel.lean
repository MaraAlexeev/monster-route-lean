import ThreeSupports

/-! The alternating Fourier kernel. Acting on a transformed column
it transposes the underlying grid, with one factor of p. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

def altK (x y : Plane p) := ZMod.stdAddChar (x.2*y.1 + y.2*(-x.1))

@[simp] theorem altK_left (x : Plane p) : altK 0 x = 1 := by simp [altK]
@[simp] theorem altK_right (x : Plane p) : altK x 0 = 1 := by simp [altK]

theorem altK_column (A : Chart p) (x : Plane p) :
    ∑ y, altK x y * fourier A y = (p:ℂ) * fourier (fun i j => A j i) x := by
  rw [Fintype.sum_prod_type]
  simp only [altK,fourier,map_add_eq_mul,mul_assoc,← mul_sum,extract]
  unfold traceRow
  simp only [mul_sum,mul_left_comm (p:ℂ)]

theorem altK_square (x z : Plane p) :
    ∑ y, altK x y * altK y z = if x = z then (p:ℂ)^2 else 0 := by
  have e (a b : ZMod p) :
      (x.2*a+b*(-x.1))+(b*z.1+z.2*(-a)) = a*(x.2-z.2)+b*(z.1-x.1) := by ring
  rw [Fintype.sum_prod_type]
  simp only [altK,← map_add_eq_mul,e]
  simp only [map_add_eq_mul,← mul_sum,← sum_mul,
    sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,sub_eq_zero]
  by_cases h : x.2 = z.2 <;> by_cases k : z.1 = x.1 <;>
    simp [Prod.ext_iff,h,k,eq_comm (a := x.1) (b := z.1),pow_two]

theorem altK_detect (u : Plane p → ℂ) (van : ∀ y, ∑ x, u x * altK x y = 0) (i : Plane p) :
    u i = 0 := by
  have e : ∑ y, (∑ x, u x * altK x y) * altK y i = 0 := by simp [van]
  simp only [sum_mul,mul_assoc] at e
  rw [sum_comm] at e
  simp only [← mul_sum,altK_square] at e
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simpa [nz] using e

theorem altK_add (x y z : Plane p) : altK (x+y) z = altK x z * altK y z := by
  rw [altK,altK,altK,← map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  ring

theorem additive_of_altK (σ : Plane p ≃ Plane p) (e : ∀ x y, altK (σ x) (σ y) = altK x y)
    (x y : Plane p) : σ (x+y) = σ x + σ y := by
  have same (z : Plane p) : altK (σ (x+y)) z = altK (σ x + σ y) z := by
    obtain ⟨w,rfl⟩ := σ.surjective z
    rw [e,altK_add,altK_add,e,e]
  by_contra ne
  have h := altK_detect (fun t => delta (σ (x+y)) t - delta (σ x + σ y) t)
    (fun z => by simp [sub_mul,sum_sub_distrib,delta,same]) (σ (x+y))
  simp [delta,ne] at h

#print axioms altK_column
#print axioms altK_detect
#print axioms additive_of_altK
end MonsterRoute.Three
