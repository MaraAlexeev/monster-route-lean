import PinnedGrid
import ThreeExtensions

/-! A holomorphic axis fixes its indicator row. For normalization only
the column at the vacuum is needed. Work at one point and use all
insertions. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three MonsterRoute.Torsion UpperHalfPlane Finset
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {p : ℕ} [Fact p.Prime] {L : Plane p → LWModule U}

variable {a : ArrayData L} {D : ModularData U (Plane p)}

theorem Pinned.invert (q : Pinned a D) (v : Test U) (z : ℂ) (hz : z ∈ upper)
    (x : Plane p) :
    actual a.simple v (-z⁻¹) x.1 x.2 =
      z^v.k * ∑ y, D.rep ModularGroup.S x y * actual a.simple v z y.1 y.2 := by
  let w : UpperHalfPlane := ⟨z,hz⟩
  have t := q.law ModularGroup.S v.k v.v v.mem x w
  rw [q.fam,q.low,autFactor_eq_denom,ModularGroup.denom_S w] at t
  simp only [← traceBlock_coe,modular_S_smul,inv_neg] at t
  exact t

theorem Pinned.axis (q : Pinned a D) (sr : StronglyRational U)
    (r : ZMod p → Plane p) (live : ∀ j, 0 = r j ↔ j = 0)
    (hol : ∀ v : Test U, Realized v.k (fun z => ∑ j, actual a.simple v z (r j).1 (r j).2)) :
    ∑ j, D.rep ModularGroup.S (r j) 0 = 1 := by
  let c (x : Plane p) := ∑ j, (D.rep ModularGroup.S (r j) x - if x = r j then 1 else 0)
  have hz : Complex.I ∈ upper := by simp [upper]
  have e : c = 0 := by
    apply point_separates _ _ sr.c2Cofinite (lowest a.simple)
      (distinguish sr a.simple a.faithful) Complex.I hz
    intro v
    have h := (hol v).invert _ hz
    simp only [fun j => q.invert v _ hz (r j),← mul_sum] at h
    have t := mul_left_cancel₀ (pow_ne_zero v.k (nz_upper hz)) h
    unfold c
    simp only [sum_mul,sub_mul]
    rw [sum_comm]
    simp only [sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    exact sub_eq_zero.mpr t
  have z := congrFun e 0
  simp only [c,live,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,Pi.zero_apply,sub_eq_zero] at z
  exact z

theorem Pinned.normalized (q : Pinned a D)
    (entry : ∀ x y, D.rep ModularGroup.S x y =
      ZMod.stdAddChar (-(x.1*y.2+x.2*y.1)) / p) : NormalizedS L := by
  intro z
  have vac (w : UpperHalfPlane) := actual_vacuum a.simple w
  rw [← vac,← vac]
  funext i j
  have t := q.invert (vacuumTest U) z z.im_pos (i,j)
  simp only [vacuumTest,entry,pow_zero,one_mul,Fintype.sum_prod_type,div_mul_eq_mul_div,
    ← sum_div] at t
  exact t

#print axioms Pinned.axis
#print axioms Pinned.normalized
end MonsterRoute.Fusion
