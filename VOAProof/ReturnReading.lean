import ForwardExpand
import LiftReturn

/-! Every finite reading for a product ending in row zero agrees
with the prescribed return in vacuum coordinates. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

namespace Column
variable {T} (C : T.Column j)

theorem probe_fixed : ∃ u : (orbifold (Subgroup.zpowers g)).carrier,
    e.f u = (C.probe T.baseIndex).u ∧ u ∈ (orbifoldVOA (Subgroup.zpowers g)).grading (C.probe T.baseIndex).degree := by
  have ph := (C.probe T.baseIndex).phase
  change (C.probe T.baseIndex).u ∈ part T.z (T.a^0)⁻¹ at ph
  rw [show (T.a^0)⁻¹ = 1 by simp,fixed] at ph
  obtain ⟨u,eq⟩ := (T.fx _).mp ph
  refine ⟨u,eq,?_⟩
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  apply e.inj
  rw [e.hom.map_L e.conformal,map_smul,eq]
  exact W.L_zero_grading _ (C.probe T.baseIndex).hom

theorem probe_index : (n:ℤ) ∣ (((C.probe T.baseIndex).index*C.c:ℕ):ℤ) := by
  have pr := Fractional.primitive T.pos
  rw [← pr.zpow_eq_one_iff_dvd,zpow_natCast,pow_mul,(C.probe T.baseIndex).root]
  change ((T.a^0)⁻¹)^C.c = 1
  rw [pow_zero,inv_one,one_pow]

theorem return_test (k : Fin n) {m h v}
    (mv : v ∈ W.grading m) (bv : v ∈ part T.z (T.a^k.val)⁻¹)
    (x : T.cell j k) (hx : x.val ∈ (T.rows k).X.twist.weight h)
    (q : ℤ) (y : T.cell j T.baseIndex)
    (eq : T.output j y = (T.rows k).Z.val ((q:ℂ)/n) v x.val) (l : ℤ) :
    bounded W n ((C.probe T.baseIndex).index*C.c) (singles (T.rows k).Z T.z (T.a^k.val)) (C.probe T.baseIndex).u
      ((C.probe T.baseIndex).degree+m) (Recovery.bound n 0 h (C.probe T.baseIndex).degree) (Recovery.bound n 0 h m) l q v x.val =
      (T.rows T.baseIndex).Z.val ((l:ℂ)/n) (C.probe T.baseIndex).u y.val := by
  rw [bounded]
  split
  next ok =>
    have dl := dvd_sub (Int.dvd_of_emod_eq_zero ok) C.probe_index
    rw [add_sub_cancel_right] at dl
    obtain ⟨p,rfl⟩ := dl
    obtain ⟨u,eu,mu⟩ := C.probe_fixed
    let t := max 0 (Recovery.bound n 0 h (C.probe T.baseIndex).degree-(n:ℤ)*p)
    have ge : t ≤ t*(n:ℤ) := le_mul_of_one_le_right (by unfold t; omega) (by have := T.pos; omega)
    have cu (d : ℕ) :
        mode ((fixedRow (T.rows k).X T.pos).YM u) (p+t+d) x.val = 0 := by
      change mode (restrictedY (T.rows k).X u) _ _ = 0
      rw [restricted_mode]
      refine weight_stop T.pos (by rw [pow_right_comm,T.per,one_pow])
        (T.rows k).X.twist (fun w ne => (T.rows k).low.trans ((T.rows k).X.low w ne))
        ((sourceInclusion g).grade _ mu) hx _ ?_
      have nn : 0 ≤ (d:ℤ)*n := by positivity
      rw [add_mul,add_mul,mul_comm p]
      unfold t at *
      omega
    change expandMap W n _ (C.probe T.baseIndex).u _ ((n:ℤ)*p+t*n) _ _ (-t) q v x.val = _
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast T.pos.ne'
    rw [show (n:ℤ)*p+t*n = (p+t)*n by ring,
      show (((n:ℤ)*p:ℤ):ℂ)/n = p by push_cast; field_simp,
      ← eu,eval_expand,forward_expand (T.rows k).Z (T.nz k) T.fixed_image u bv _
        _ _ _ (product_stop (e.grade _ mu) mv) cu (T.stop_return k mv x hx) _ _ _ (by omega),
      show -t+(p+t) = p by ring,vacuum_fixed,← eq]
    rfl
  next miss =>
    rw [(C.probe T.baseIndex).test_support (T.rows T.baseIndex).law.row T.period (T.nz _) (T.root_eq _) C.c
      (by rw [pow_right_comm,C.align]) y.property l miss]
    rfl

#print axioms return_test
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
