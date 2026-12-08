import MiddleReading
import SilentPairs

/-! One genuine ordinary intertwiner for all columns of each realized
row. Each nonzero pair in the indicated phases has a nonzero series.
The Jacobi identity here has an arbitrary common fixed insertion. -/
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


open VOA.LogTensor VOA.Huang.LiRegular

def genuine {e : ExtendsFixed g W} (pos : 0 < n) (per : g^n = 1)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule) (p t : ℤ) :
    IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g) :=
  ordered (sourceForm g iv rd) (alongForm e iq rq) (fixedRow s pos) (firstSwap pos per H p) t

theorem genuine_live {e : ExtendsFixed g W} (pos : 0 < n) (per : g^n = 1)
    (sw : W.IsSimple) (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fixedRange : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (inj : ∀ w, z w = b • w → P w = 0 → w = 0)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    (p t : ℤ) (j : Fin n) {y x} (hy : y ∈ part z b⁻¹) (ny : y ≠ 0)
    (hx : x ∈ piece s r j) (nx : x ≠ 0) :
    ∃ q, (genuine pos per iv rd iq rq H p t).val q y x ≠ 0 := by
  let a := Fractional.root n ^ j.val
  have pr := Fractional.primitive pos
  have na : a ≠ 0 := pow_ne_zero _ (pr.ne_zero pos.ne')
  have ra : a^n = 1 := by unfold a; rw [pow_right_comm,pr.pow_eq_one,one_pow]
  obtain ⟨_,v,_,bv,nv,sv⟩ := short_ordinary pos pz (inv_ne_zero nb)
    (by rw [inv_pow,rb,inv_one]) hy ny
  obtain ⟨h,w,hw,aw,nw,short⟩ := short_twisted pos per row na ra
    (End.mem_eigenspace_iff.mp hx) nx
  obtain ⟨q,u,live⟩ := first_live pos per iq rq pz na ra nb rb row im inj H eq p bv nv sv aw nw
  have zero : L1m (fixedRow s pos) w = 0 := by
    change mode (restrictedY s (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 2 w = 0
    rw [restricted_mode]
    exact short
  obtain ⟨d,nd⟩ := ordered_live (sourceForm g iv rd) (alongForm e iq rq) (fixedRow s pos)
    (firstSwap pos per H p) t (h := h) hw zero (y := v) (v := u) (q := q) live
  exact whole_rectangle pos row j sw pz (inv_ne_zero nb) fixedRange
    (genuine pos per iv rd iq rq H p t) bv (End.mem_eigenspace_iff.mpr aw) nd hy hx ny nx

theorem realized_intertwiners (sv : StronglyRational V) (sw : StronglyRational W)
    {e : ExtendsFixed g W} (cy : Cyclic n e) :
    ∃ (z : Aut W) (c : ℂ), IsPrimitiveRoot c n ∧ orderOf z = n ∧
      (∀ u, z u = u ↔ u ∈ LinearMap.range e.f) ∧
      ∀ i : ℕ, 0 < i → i < n →
        ∃ (s : Sample (g^i) n) (r : End ℂ s.carrier) (P : B →ₗ[ℂ] s.carrier)
          (pos : 0 < n) (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)),
          Row s r ∧ LinearMap.range P = piece s r ⟨0,pos⟩ ∧
          (∀ u k x, P (W.smul (e.f u) k x) = s.twist.YM u.val ((n:ℤ)*k) (P x)) ∧
          (∀ x, P (z x) = c^i • P x) ∧ (∀ x, z x = c^i • x → P x = 0 → x = 0) ∧
          ∀ j y, y ∈ part z (c^i)⁻¹ → y ≠ 0 → ∀ x, x ∈ piece s r j → x ≠ 0 →
            ∃ q, Z.val q y x ≠ 0 := by
  obtain ⟨hn,ord,z,c,pr,oz,fx,edges⟩ := cy
  have pos : 0 < n := by omega
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have pz : z^n = 1 := by rw [← oz,pow_orderOf_eq_one]
  obtain ⟨F,iv,rd,_⟩ := DoubleCover.normalized sv
  obtain ⟨Q,iq,rq,_⟩ := DoubleCover.normalized sw
  refine ⟨z,c,pr,oz,fx,fun i hi lt => ?_⟩
  have nb := pow_ne_zero i (pr.ne_zero pos.ne')
  have rb : (c^i)^n = 1 := by rw [pow_right_comm,pr.pow_eq_one,one_pow]
  obtain ⟨s,r,P,row,im,act,ph,inj⟩ := sector_row hn ord sv.simple (edges i hi lt)
  obtain ⟨H,eq,_⟩ := column_hom pos pz nb rb row im act ph inj (fun u => (fx _).mpr ⟨u,rfl⟩)
  exact ⟨s,r,P,pos,genuine pos per iv rd iq rq H 0 0,row,im,act,ph,inj,
    fun j _ hy ny _ hx nx =>
      genuine_live pos per sw.simple iv rd iq rq pz nb rb fx row im inj H eq 0 0 j hy ny hx nx⟩

#print axioms realized_intertwiners
#print axioms genuine_live
end MonsterRoute.PowerSectors.Desc
end
