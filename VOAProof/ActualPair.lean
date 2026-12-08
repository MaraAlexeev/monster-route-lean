import DescendantPair
import PairVector
import BothDirections

/-! The identity for the prescribed return operator. This step checks
the branch, the normalization and the actual map on each phase. -/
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

variable {data : ThreePoints F Q s r P z b}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
open Fractional.Jet (J)

theorem RowProducts.placed (law : RowProducts e z b F Q s r P pos per data Z)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ H, AxisData e z b s r P pos H ∧
      ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x := by
  have fix : ∀ u, z (e.f u) = e.f u := fun u => (fx _).mpr ⟨u,rfl⟩
  have pass := passage (e := e) pos pz nb rb law.row law.image law.act law.phase law.injective
  obtain ⟨H,eq,left⟩ := column_hom pos pz nb rb law.row law.image law.act law.phase law.injective fix
  refine ⟨H,⟨pass,fix,law.act,?_,?_⟩,eq⟩
  · intro w
    have h : P w ∈ LinearMap.range P := ⟨w,rfl⟩
    rw [law.image,piece,End.mem_eigenspace_iff] at h
    simpa using h
  · intro w bw
    apply sub_eq_zero.mp
    apply law.injective _ (mem.mp ((part z b).sub_mem (eq _).1 bw))
    rw [map_sub,left _ ⟨w,rfl⟩,sub_self]

include axis in
theorem RowProducts.ordered (law : RowProducts e z b F Q s r P pos per data Z)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (nonneg : 0 ≤ s.w.re)
    (fx : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (R : B →ₗ[ℂ] A) (back : ∀ v, R (e.f v) = v.val)
    (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (oneV : ∀ x, x ∈ V.grading 1 → V.L 1 x = 0)
    (one : ∀ x, x ∈ W.grading 1 → W.L 1 x = 0)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {h : ℂ} (nh : h ≠ 0) (rh : h^n = 1) {j : ℕ} (phase : h^i = Fractional.root n ^ j)
    {a t c : ℤ} {y w : B} {u : A}
    (ay : y ∈ W.grading a) (by' : y ∈ part z b⁻¹)
    (tw : w ∈ W.grading t) (bw : w ∈ part z b)
    (cu : u ∈ V.grading c) (bu : u ∈ part g h⁻¹)
    (l p K : ℤ) (ok : (K+j)%n = 0) (high : (a+c)*(n:ℤ) ≤ K) :
    J l (-1) (fun j => Z.val ((K:ℂ)/n+l-j) y
      ((outgoing axis per (-1)).val (p-(K:ℂ)/n+j) w u)) =
    J ((K:ℂ)/n) 1 (fun j => V.smul (R (W.smul y (l+j) w)) (p-j) u) := by
  let _ : NeZero n := ⟨pos.ne'⟩
  have rh' : (h⁻¹)^n = 1 := by rw [inv_pow,rh,inv_one]
  have charge (q) : r ((outgoing axis per (-1)).val q w u) =
      h⁻¹ • (outgoing axis per (-1)).val q w u := by
    by_cases nz : (outgoing axis per (-1)).val q w u = 0
    · rw [nz,map_zero,smul_zero]
    exact (outgoing_support axis per (-1) bu nz).1
  refine pair_vector Z (outgoing axis per (-1)) R iv rd per nh rh comm ay tw cu bu ?_ ?_ ?_ l p K ok high
  · intro q m
    by_cases nz : Z.val q y ((outgoing axis per (-1)).val m w u) = 0
    · rw [nz]; exact Submodule.zero_mem _
    exact (law.support _ (inv_ne_zero nh) rh' y by' _ (charge m) q nz).1
  · intro q
    obtain ⟨v,hv⟩ := (fx _).mp (fixed.mp (show W.smul y q w ∈ part z 1 from by simpa only [inv_mul_cancel₀ nb] using multiply by' bw q))
    rw [← hv,back]
    exact fixed.mpr (v.property g (Subgroup.mem_zpowers g))
  intro d v dv bv L D N allowed bound wt
  have id := descendant_fits axis per iv rd iq rq norm nonneg fx R back comm oneV one
    pz nb rb nh rh phase ay by' tw bw cu bu dv bv L D N allowed bound wt
  refine Eq.trans ?_ id
  refine Jet.congr fun j => ?_
  unfold orderedAt
  have grid : (N:ℂ)/n+L-j = ((N+(L-j)*n:ℤ):ℂ)/n := by
    rw [Residue.shift_ratio,Int.cast_sub,Int.cast_natCast]
    ring
  have e' := all_modes pos per iv rd iq rq H 0 data (inv_ne_zero nh) rh' axis.pass eq by'
    (charge ((D:ℂ)-N/n+j)) pz nb rb pos (N+(L-j)*n)
  rw [neg_zero,zero_sub] at e'
  rw [grid,law.modes_eq _ (inv_ne_zero nh) rh' n pos y by' _ (charge _),e']

#print axioms RowProducts.ordered
end MonsterRoute.PowerSectors.Desc
end
