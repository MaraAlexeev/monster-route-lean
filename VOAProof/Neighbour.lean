import Regular
import Lattice

/-! The integer search in Lattice.lean applies to the very same Cartan
lattice and Weyl vector used by principalShift. Numerators below have
denominator 30. The glue congruence is (R,x) + 31 k = 0 mod 30. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.CartanLattices Alcove

def coords (x : E) : List ℤ :=
  [x 0+2*x 1-2*x 2, -x 0+2*x 1+2*x 2-2*x 3,
   -x 0+2*x 3-2*x 4, -x 0+2*x 4-2*x 5, -x 0+2*x 5-2*x 6,
   -x 0+2*x 6-2*x 7, -x 0+2*x 7, x 0]

theorem member (x : E) : Shift.E8 (coords x) := by
  refine ⟨rfl,?_,(x 0 % 2).toNat,by omega,?_⟩
  · simp only [coords,List.sum_cons,List.sum_nil]; omega
  · intro t ht
    simp [coords] at ht
    rcases ht with e|e|e|e|e|e|e|e <;> subst t <;> omega

theorem dot (x : E) : Shift.dot Shift.rho (coords x) = 2 * B rho x := by
  rw [height]
  simp [Shift.dot,Shift.rho,coords,Fin.sum_univ_succ]
  ring

theorem sq (a : ℤ) : (Shift.sq a : ℤ) = a^2 := by
  simp [Shift.sq,pow_two]

theorem norm (x : E) (k : ℤ) :
    (Shift.lengthSq k Shift.rho (coords x) : ℤ) =
      4 * B ((30:ℤ) • x + k • rho) ((30:ℤ) • x + k • rho) := by
  have q := quad_E8 x
  change B x x = _ at q
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    sym x rho,rho_norm,q,height x]
  simp [Shift.lengthSq,Shift.rho,coords,sq,Fin.sum_univ_succ]
  ring

abbrev F := triple.form

def num (x : triple.carrier) (k : ℤ) := (30:ℤ) • x + k • diagonal
def glue (x : triple.carrier) (k : ℤ) := 30 ∣ F diagonal x + 31*k

theorem three (x y : triple.carrier) :
    F x y = B (x 0) (y 0) + B (x 1) (y 1) + B (x 2) (y 2) :=
  Fin.sum_univ_three (fun i => B (x i) (y i))

theorem bounded (x : triple.carrier) (k : ℕ) (hk : k < 30) (h : glue x k) :
    F (num x k) (num x k) ≠ 1800 := by
  unfold glue at h
  rw [three] at h
  unfold diagonal at h
  have t := Shift.no_roots k hk _ _ _ (member (x 0)) (member (x 1)) (member (x 2))
    (by erw [dot,dot,dot]; omega)
  intro he
  rw [three] at he
  have eq (i : Fin 3) :
      (Shift.lengthSq k Shift.rho (coords (x i)) : ℤ) = 4 * B (num x k i) (num x k i) :=
    norm (x i) k
  have := eq 0; have := eq 1; have := eq 2
  omega

theorem rootless (x : triple.carrier) (k : ℤ) (h : glue x k) :
    F (num x k) (num x k) ≠ 1800 := by
  let y := x + (k/30) • diagonal
  let j := (k%30).toNat
  have cast : (j:ℤ) = k%30 := by unfold j; omega
  have eq : num y j = num x k := by
    unfold num y
    rw [smul_add,smul_smul,add_assoc,← add_smul,cast,Int.mul_ediv_add_emod]
  have g : glue y j := by
    unfold glue y
    rw [map_add,map_smul,smul_eq_mul,show F diagonal diagonal = 1860 from diagonal_norm,cast]
    unfold glue at h
    omega
  rw [← eq]
  exact bounded y j (by omega) g

#print axioms rootless
end MonsterRoute.Neighbour
