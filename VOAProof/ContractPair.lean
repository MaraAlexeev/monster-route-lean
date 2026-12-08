import PrimaryPair
import FuseJets
import CrossBinomial

/-! Contract the two states first. The powers from skew symmetry
and adjointness combine with the fractional binomial from Jacobi. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

open Fractional.Jet (J)

def Lowers (V : VertexOperatorAlgebra A) (T : ℕ → A) (C : ℂ) : Prop :=
  (∃ N, ∀ i ≥ N, T i = 0) ∧
    ∀ i j : ℕ, ((j.factorial:ℂ)⁻¹) • (V.L 1^j) (T i) =
      cbinom (C-i) j • T (i+j)

theorem lowers_modes {y w : A} {m : ℤ} (my : y ∈ V.grading m)
    (hy : V.L 1 y = 0) (hw : V.L 1 w = 0) (l : ℤ) :
    Lowers V (fun i => V.smul y (l+i) w) (2*m-l-2) := by
  obtain ⟨d,hd⟩ := V.toPreVertexAlgebra.smul_eventually_zero y w
  refine ⟨⟨(d-l).toNat,fun i hi => hd _ (by omega)⟩,fun i j => ?_⟩
  dsimp only
  rw [L1pow_smul_qp_w my hy hw,smul_smul,cbinom,div_eq_mul_inv,mul_comm,
    show l+((i+j:ℕ):ℤ) = l+i+j by omega]
  congr 2
  refine prod_congr rfl fun k _ => ?_
  push_cast
  ring

theorem lowers_along {T : ℕ → A} {C : ℂ} (e : Inclusion V W) :
    Lowers W (fun i => e.f (T i)) C ↔ Lowers V T C := by
  unfold Lowers
  simp only [← powers_along,← map_smul,e.inj.eq_iff,map_eq_zero_iff _ e.inj]

theorem contract_one {D : A →ₗ[ℂ] A →ₗ[ℂ] ℂ} (law : PrimaryPair V D)
    (other : PrimaryPair V D.flip) {w y : A} {b : ℤ}
    (mw : w ∈ V.grading b) (hw : V.L 1 w = 0) (hy : V.L 1 y = 0)
    {T : ℕ → A} {C : ℂ} (low : Lowers V T C) (l : ℤ) (i : ℕ) :
    D (V.smul (T i) (2*b-2-(l+i)) w) y =
      negOnePow b • J (C-i) (-1) (fun j => D (T (i+j)) (V.smul y (l+((i+j:ℕ):ℤ)) w)) := by
  rw [primary_skew law other mw hw hy]
  apply congrArg (negOnePow b • ·)
  apply finsum_congr
  intro j
  have e := congrArg (fun x => D x (V.smul y (l+i+j) w)) (low.2 i j)
  simp only [map_smul,LinearMap.smul_apply] at e
  dsimp only
  rw [show l+((i+j:ℕ):ℤ) = l+i+j by omega,coeff,div_eq_mul_inv,mul_smul,e,
    mul_comm (cbinom _ _),mul_smul]

theorem contract_sum {D : A →ₗ[ℂ] A →ₗ[ℂ] ℂ} (law : PrimaryPair V D)
    (other : PrimaryPair V D.flip) {w y : A} {b : ℤ}
    (mw : w ∈ V.grading b) (hw : V.L 1 w = 0) (hy : V.L 1 y = 0)
    {T : ℕ → A} {C : ℂ} (low : Lowers V T C) (l : ℤ) (X : ℂ) :
    J X 1 (fun i => D (V.smul (T i) (2*b-2-(l+i)) w) y) =
      negOnePow b • J (C-X) (-1) (fun t => D (T t) (V.smul y (l+t) w)) := by
  obtain ⟨N,stop⟩ := low.1
  let f := fun t : ℕ => D (T t) (V.smul y (l+t) w)
  have z (t) (h : N ≤ t) : f t = 0 := by simp [f,stop t h]
  simp_rw [contract_one law other mw hw hy low,Jet.scale]
  apply congrArg (negOnePow b • ·)
  have e := reverse_sum X (C-X) (fun t => (-1:ℂ)^t • f t) N
    (fun t h => by rw [z t h,smul_zero])
  rw [show X+(C-X) = C by ring] at e
  change J X 1 (fun i => J (C-i) (-1) (fun j => f (i+j))) = J (C-X) (-1) f
  rw [Jet.box _ _ _ N (fun i hi => by
    rw [show (fun j => f (i+j)) = fun _ => 0 from funext (fun j => z _ (by omega)),Jet.zero]),
    Jet.box _ _ _ N z]
  simp only [one_pow,mul_one,mul_smul]
  refine Eq.trans ?_ e
  refine sum_congr rfl fun i _ => ?_
  rw [Jet.box _ _ _ N (fun j hj => z _ (by omega))]
  apply congrArg (cbinom X i • ·)
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add,smul_smul,show ((-1:ℂ)^i * cbinom (C-i) j) * ((-1)^i * (-1)^j) = ((-1:ℂ)^i)^2 * (cbinom (C-i) j * (-1)^j) by ring,
    show ((-1:ℂ)^i)^2 = 1 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
  rw [one_mul]

#print axioms contract_sum
end MonsterRoute.PowerSectors.Desc
end
