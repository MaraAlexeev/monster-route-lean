import Quintic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Differentiate the quintic interpolation formula with input Xⱼ times
an arbitrary quartic, then sum over j. Euler's identity gives a second
family of exact shell sums without any choice of orthogonal coordinates. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open MvPolynomial
variable {L : Lat} (S : System L)
local notation "dot" => B (L := L)
local notation "sq" => Q (L := L)

def D (t q : ℚ) := 70*t^4 - 56*q*t^2 + 4*q^2
private def Dt (t q : ℚ) := 20*t^4 - 15*q*t^2 + q^2
private def Dq (t q : ℚ) := -5*t^3 + 2*q*t

private theorem lin_diff (f : L.carrier →ₗ[ℤ] ℤ) (j : E) :
    pderiv j (S.lin f) = C (f (S.b j) : ℚ) := by
  simp [System.lin,map_sum,pderiv_X,Pi.single_apply]

private theorem quad_diff (y : L.carrier) (j : E) :
    eval (S.coords y) (pderiv j S.quad) = 2 * dot (S.b j) y := by
  simp only [System.quad,map_sum,pderiv_mul,pderiv_X,lin_diff,map_add,map_mul,
    eval_X,S.lin_eval,eval_C,Finset.sum_add_distrib]
  have t : ∑ i : E, eval (S.coords y) (Pi.single (M := fun _ => Poly) j 1 i) * (L.form (S.b i) y : ℚ) =
      dot (S.b j) y := by simp [Pi.single_apply,apply_ite,B]
  rw [t]
  simp only [L.isSymm.eq (S.b _) (S.b j)]
  unfold B
  rw [S.expand]
  ring

private theorem kernel_diff (i : S.I) (y : L.carrier) (j : E) :
    eval (S.coords y) (pderiv j (S.kernel i)) =
      Dt (dot (S.v i) y) (sq y) * dot (S.v i) (S.b j) +
      2 * Dq (dot (S.v i) y) (sq y) * dot y (S.b j) := by
  simp only [System.kernel,map_add,pderiv_mul,pderiv_C,pderiv_pow,lin_diff,
    map_mul,map_pow,map_natCast,map_zero,eval_C,S.lin_eval,S.quad_eval,quad_diff,Dt,Dq,B,
    L.isSymm.eq (S.b j) y]
  norm_num
  ring

private theorem direction (i : S.I) (y : L.carrier) :
    ∑ j, S.coords (S.v i) j * eval (S.coords y) (pderiv j (S.kernel i)) =
      D (dot (S.v i) y) (sq y) := by
  let t := dot (S.v i) y
  let q := sq y
  calc
    _ = Dt t q * (∑ j, S.coords (S.v i) j * dot (S.v i) (S.b j)) +
        (2 * Dq t q) * (∑ j, S.coords (S.v i) j * dot y (S.b j)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [kernel_diff]
      dsimp only [t,q]
      ring
    _ = _ := by
      simp only [t,q,Q,B,S.expand,S.norm,L.isSymm.eq y (S.v i),D,Dt,Dq]
      push_cast
      ring

private theorem euler (p : Poly) (h : p.IsHomogeneous 4) :
    ∑ j : E, pderiv j (X j * p) = 28 * p := by
  simp only [pderiv_mul,pderiv_X_self,one_mul,Finset.sum_add_distrib,h.sum_X_mul_pderiv,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,E,nsmul_eq_mul]
  norm_num
  ring

theorem System.divergence (p : Poly) (h : p.IsHomogeneous 4) (y : L.carrier) :
    ∑ i, eval (S.coords (S.v i)) p * D (dot (S.v i) y) (sq y) =
      80640 * eval (S.coords y) p := by
  have eq (j : E) := congrArg (fun z : Poly => eval (S.coords y) (pderiv j z))
    (S.interpolate_poly (X j * p) ((isHomogeneous_X ℚ j).mul h))
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq j)
  simp only [map_sum,pderiv_C_mul] at t
  simp only [map_mul,eval_X,eval_C] at t
  rw [Finset.sum_comm,← Finset.mul_sum,← map_sum,euler p h,map_mul,map_ofNat] at t
  trans 2880 * (28 * eval (S.coords y) p)
  · refine Eq.trans ?_ t
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← direction S i y,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  ring

#print axioms System.divergence
end MonsterRoute.Canonical.Kissing
