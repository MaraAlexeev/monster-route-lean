import AxisProduct
import ReturnSpan

/-! One normalized intertwiner for the whole row. It agrees on the
common column, works on every output grid and spans each occupied
target phase. All objects come from the given realized move. -/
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


variable {e : ExtendsFixed g W}

structure RowProducts (e : ExtendsFixed g W) (z : Aut W) (b : ℂ)
    (F : InvariantForm V) (Q : InvariantForm W)
    (s : Sample (g^i) n) (r : End ℂ s.carrier) (P : B →ₗ[ℂ] s.carrier)
    (pos : 0 < n) (per : g^n = 1) (data : ThreePoints F Q s r P z b)
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)) : Prop where
  row : Row s r
  image : LinearMap.range P = piece s r ⟨0,pos⟩
  act : ∀ u j x, P (W.smul (e.f u) j x) = s.twist.YM u.val ((n:ℤ)*j) (P x)
  phase : ∀ w, P (z w) = b • P w
  injective : ∀ w, z w = b • w → P w = 0 → w = 0
  axis : ∀ y ∈ part z b⁻¹, ∀ w ∈ part z b, ∀ q : ℤ,
    ∃ v : (orbifold (Subgroup.zpowers g)).carrier,
      Z.val (q:ℂ) y (P w) = v.val ∧ W.smul y q w = e.f v
  modes_eq : ∀ a (na : a ≠ 0) (ra : a^n = 1) (D : ℕ), 0 < D →
    ∀ y ∈ part z b⁻¹, ∀ x, r x = a • x → ∀ u : ℤ,
      Z.val ((u:ℂ)/D) y x = modes W s D (vertical W s pos per (tensorAt data na ra)) u y x
  support : ∀ a : ℂ, a ≠ 0 → a^n = 1 → ∀ y ∈ part z b⁻¹, ∀ x, r x = a • x →
    ∀ q, Z.val q y x ≠ 0 → Z.val q y x ∈ part g a ∧ ∃ u : ℤ, q = (u:ℂ)/n
  live : ∀ j y, y ∈ part z b⁻¹ → y ≠ 0 → ∀ x, x ∈ piece s r j → x ≠ 0 →
    ∃ q, Z.val q y x ≠ 0

theorem products_of_maps (sw : StronglyRational W)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (pos : 0 < n) (per : g^n = 1) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (act : ∀ u j x, P (W.smul (e.f u) j x) = s.twist.YM u.val ((n:ℤ)*j) (P x))
    (ph : ∀ w, P (z w) = b • P w) (inj : ∀ w, z w = b • w → P w = 0 → w = 0) :
    ∃ (data : ThreePoints F Q s r P z b)
      (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)),
      RowProducts e z b F Q s r P pos per data Z := by
  have pass := passage (e := e) pos pz nb rb row im act ph inj
  have data := three_points (e := e) iv rd iq rq pos per pz nb rb row im act ph inj
  have fix : ∀ u, z (e.f u) = e.f u := fun u => (fx _).mpr ⟨u,rfl⟩
  obtain ⟨H,eq,left⟩ := column_hom pos pz nb rb row im act ph inj fix
  have axis : AxisData e z b s r P pos H := by
    refine ⟨pass,fix,act,?_,?_⟩
    · intro w
      have h : P w ∈ LinearMap.range P := ⟨w,rfl⟩
      rw [im,piece,End.mem_eigenspace_iff] at h
      simpa using h
    · intro w bw
      apply sub_eq_zero.mp
      apply inj _ (mem.mp ((part z b).sub_mem (eq _).1 bw))
      rw [map_sub,left _ ⟨w,rfl⟩,sub_self]
  exact ⟨data,genuine pos per iv rd iq rq H 0 (-0-1),row,im,act,ph,inj,
    fun _ hy _ bw => axis_product per iv rd iq rq axis 0 data eq norm pz nb rb fx hy bw,
    fun _ na ra _ pd _ hy _ hx =>
      all_modes pos per iv rd iq rq H 0 data na ra pass eq hy hx pz nb rb pd,
    fun _ na ra _ hy _ hx _ =>
      all_support pos per iv rd iq rq H 0 data na ra pass eq hy hx pz nb rb,
    fun j _ hy ny _ hx nx =>
      genuine_live pos per sw.simple iv rd iq rq pz nb rb fx row im inj H eq 0 (-0-1) j hy ny hx nx⟩

theorem normalized_row (sv : StronglyRational V) (sw : StronglyRational W)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (hn : 1 < n) (ord : orderOf g = n) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) (edge : Sector n i e z b)
    (pos : 0 < n) (per : g^n = 1) :
    ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier) (L : B →ₗ[ℂ] t.carrier)
      (data : ThreePoints F Q t R L z b)
      (Z : IntertwiningOperator (along e) (fixedRow t pos) (fixedSource g)),
      RowProducts e z b F Q t R L pos per data Z := by
  obtain ⟨t,R,L,row,im,act,ph,inj⟩ := sector_row hn ord sv.simple edge
  exact ⟨t,R,L,products_of_maps sw iv rd iq rq norm pos per pz nb rb fx row im act ph inj⟩

theorem normalized_returns (sv : StronglyRational V) (sw : StronglyRational W)
    (cy : Cyclic n e) :
    ∃ (pos : 0 < n) (per : g^n = 1) (F : InvariantForm V) (Q : InvariantForm W)
      (z : Aut W) (c : ℂ), F.IsFullyInvariant ∧ F.leftRadical = ⊥ ∧
      F.form V.vacuum V.vacuum = 1 ∧ Q.IsFullyInvariant ∧ Q.leftRadical = ⊥ ∧
      Q.form W.vacuum W.vacuum = 1 ∧ IsPrimitiveRoot c n ∧ orderOf z = n ∧
      (∀ u, z u = u ↔ u ∈ LinearMap.range e.f) ∧
      ∀ i : ℕ, 0 < i → i < n →
        ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier) (L : B →ₗ[ℂ] t.carrier)
          (data : ThreePoints F Q t R L z (c^i))
          (Z : IntertwiningOperator (along e) (fixedRow t pos) (fixedSource g)),
          RowProducts e z (c^i) F Q t R L pos per data Z := by
  obtain ⟨hn,ord,z,c,pr,oz,fx,edges⟩ := cy
  have pos : 0 < n := by omega
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have pz : z^n = 1 := by rw [← oz,pow_orderOf_eq_one]
  obtain ⟨F,iv,rd,nv⟩ := DoubleCover.normalized sv
  obtain ⟨Q,iq,rq,nw⟩ := DoubleCover.normalized sw
  refine ⟨pos,per,F,Q,z,c,iv,rd,nv,iq,rq,nw,pr,oz,fx,fun i hi lt => ?_⟩
  exact normalized_row sv sw iv rd iq rq (nv.trans nw.symm) hn ord pz
    (pow_ne_zero i (pr.ne_zero pos.ne')) (by rw [pow_right_comm,pr.pow_eq_one,one_pow])
    fx (edges i hi lt) pos per

#print axioms normalized_returns
end MonsterRoute.PowerSectors.Desc
end
