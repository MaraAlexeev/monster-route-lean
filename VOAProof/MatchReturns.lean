import ProductPhase
import AllRows

/-! The calibrated operator recovers the actual normalized returns
of the given grid on the whole inverse phase and the entire row. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {t : Sample (g^j) n} {a : End ℂ t.carrier}
    {z : Aut W} {b : ℂ} {e : ExtendsFixed g W}
    {F : InvariantForm V} {Q : InvariantForm W}
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "R" => (along e)

variable {P : B →ₗ[ℂ] s.carrier} {T : B →ₗ[ℂ] t.carrier}
    {per : g^n = 1}
    {data : ThreePoints F Q s r P z b}
    {other : ThreePoints F Q t a T z b⁻¹}
    {Z : IntertwiningOperator (along e) (fixedRow s (NeZero.pos n)) (fixedSource g)}
    {O : IntertwiningOperator (along e) (fixedRow t (NeZero.pos n)) (fixedSource g)}
    (law : RowProducts e z b F Q s r P (NeZero.pos n) per data Z)
    (invLaw : RowProducts e z b⁻¹ F Q t a T (NeZero.pos n) per other O)
    (H : ((fixedRow s (NeZero.pos n))).toWeakModule.Hom ((along e)).toWeakModule)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)

include law eq in
theorem original_value (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {y} (hy : y ∈ part z b⁻¹) (q x) :
    (genuine pos per iv rd iq rq H 0 (-0-1)).val q y x = Z.val q y x := by
  let J := genuine pos per iv rd iq rq H 0 (-0-1)
  have pass := passage (e := e) pos pz nb rb law.row law.image law.act law.phase law.injective
  have cellEq (c : ℂ) (nc : c ≠ 0) (rc : c^n = 1) (v) (hv : r v = c • v) :
      J.val q y v = Z.val q y v := by
    by_cases grid : ∃ l : ℤ, q = (l:ℂ)/n
    · obtain ⟨l,h⟩ := grid
      rw [h,law.modes_eq c nc rc n pos y hy v hv]
      exact all_modes pos per iv rd iq rq H 0 data nc rc pass eq hy hv pz nb rb pos l
    have jz : J.val q y v = 0 := by
      by_contra ne
      exact grid (all_support pos per iv rd iq rq H 0 data nc rc pass eq hy hv pz nb rb ne).2
    have zz : Z.val q y v = 0 := by
      by_contra ne
      exact grid (law.support c nc rc y hy v hv q ne).2
    exact jz.trans zz.symm
  rw [← project_total law.row x,map_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  have pr := Fractional.primitive pos
  exact cellEq _ (pow_ne_zero k.val (pr.ne_zero (NeZero.ne n)))
    (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) _ (End.mem_eigenspace_iff.mp (in_cell law.row k x))

include law invLaw eq in
theorem aligned_turn (D : Identification s t)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (cal : ∀ w x, pair X (D.iso (T w)) x = Q.form w (H.toLinearMap x)) :
    Rotates D r a := by
  obtain ⟨w,_,x,hx⟩ := column_hit law H eq iq rq pz nb rb
  have ny : T w ≠ 0 := by
    intro no
    apply hx
    rw [← cal,no,map_zero,map_zero,LinearMap.zero_apply]
  have neutral : a (T w) = T w := by
    have m : T w ∈ LinearMap.range T := ⟨w,rfl⟩
    rw [invLaw.image,PowerSectors.piece,End.mem_eigenspace_iff] at m
    simpa using m
  refine rotate_pair D per law.row invLaw.row ny ?_
  intro v
  have same : H.toLinearMap (r v) = H.toLinearMap v := by
    apply sub_eq_zero.mp
    apply law.injective _ (mem.mp ((part z b).sub_mem (eq _).1 (eq _).1))
    rw [map_sub,(eq _).2,(eq _).2,axis_cycle law.row,sub_self]
  rw [neutral,cal,cal,same]

include law invLaw in
theorem extend_returns (sv : Good (pack V)) (inverse : g^j = (g^i)⁻¹)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ D : Identification s t, Rotates D r a ∧ ∀ y ∈ part z b⁻¹, ∀ q x,
      (turned D per (sourceForm g iv rd)).val q (T y) x = Z.val q y x := by
  obtain ⟨L,hl,_⟩ := column_hom pos pz nb rb law.row law.image law.act law.phase law.injective
    (fun u => (fx _).mpr ⟨u,rfl⟩)
  obtain ⟨D,h⟩ := aligned law invLaw L hl sv inverse iq rq pz nb rb fx
  refine ⟨D,aligned_turn law invLaw L hl D iq rq pz nb rb h,fun y hy q x => ?_⟩
  exact (extension_value D per L (takeHom invLaw) iv rd iq rq h q y x).trans
    (original_value law L hl iv rd iq rq pz nb rb hy q x)

#print axioms extend_returns
end MonsterRoute.Opposite
end
