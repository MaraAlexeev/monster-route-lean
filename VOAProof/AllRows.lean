import OriginalRow
import InteriorFixed

/-! The ordinary row and all the twisted rows can use the same return
construction. Retain an explicit identification on row zero. -/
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


variable {e : ExtendsFixed g W} {pos : 0 < n} {per : g^n = 1}

structure Prepared (e : ExtendsFixed g W) (z : Aut W) (a : ℂ)
    (F : InvariantForm V) (Q : InvariantForm W) (pos : 0 < n) (per : g^n = 1)
    (i : Fin n) where
  X : Sample (g^i.val) n
  R : End ℂ X.carrier
  L : B →ₗ[ℂ] X.carrier
  data : ThreePoints F Q X R L z (a^i.val)
  Z : IntertwiningOperator (along e) (fixedRow X pos) (fixedSource g)
  law : RowProducts e z (a^i.val) F Q X R L pos per data Z
  low : 0 ≤ X.w.re
  origin : i.val = 0 → ∃ E : X.carrier ≃ₗ[ℂ] A,
    (∀ x, E (R x) = g (E x)) ∧ (∀ v, E (L (e.f v)) = v.val) ∧
    (∀ v q x, E (X.twist.YM v q x) = padded V n v q (E x)) ∧
    (∀ h x, x ∈ X.twist.weight h ↔ E x ∈ adjWeight V h)

structure ReturnGrid (e : ExtendsFixed g W) (n : ℕ) where
  pos : 0 < n
  per : g^n = 1
  z : Aut W
  a : ℂ
  pr : IsPrimitiveRoot a n
  oz : orderOf z = n
  fx : ∀ v, z v = v ↔ v ∈ LinearMap.range e.f
  sw : W.IsSimple
  F : InvariantForm V
  Q : InvariantForm W
  rows : ∀ i, Prepared e z a F Q pos per i

def PositiveRows (T : ReturnGrid e n) : Prop :=
  ∀ i : Fin n, i.val ≠ 0 → 0 < (T.rows i).X.w.re

/-- The invariant forms used to construct the grid can be retained
with the common vacuum normalization. -/
structure ReturnGrid.MatchedForms (T : ReturnGrid e n) : Prop where
  iv : T.F.IsFullyInvariant
  rd : T.F.leftRadical = ⊥
  iq : T.Q.IsFullyInvariant
  rq : T.Q.leftRadical = ⊥
  norm : T.F.form V.vacuum V.vacuum = T.Q.form W.vacuum W.vacuum

theorem matched_rows (sv : StronglyRational V) (sw : StronglyRational W)
    (hn : 1 < n) (ord : orderOf g = n) {c : ℂ}
    (pr : IsPrimitiveRoot c n) (oz : orderOf z = n)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (edges : ∀ i : ℕ, 0 < i → i < n → Sector n i e z (c^i)) :
    ∃ T : ReturnGrid e n, PositiveRows T ∧ T.z = z ∧ T.a = c ∧ T.MatchedForms := by
  have pos : 0 < n := by omega
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have pz : z^n = 1 := by rw [← oz,pow_orderOf_eq_one]
  obtain ⟨F,iv,rd,nv⟩ := DoubleCover.normalized sv
  obtain ⟨Q,iq,rq,nw⟩ := DoubleCover.normalized sw
  suffices rows : ∀ i, ∃ R : Prepared e z c F Q pos per i, i.val ≠ 0 → 0 < R.X.w.re by
    choose rs h using rows
    exact ⟨⟨pos,per,z,c,pr,oz,fx,sw.simple,F,Q,rs⟩,h,rfl,rfl,⟨iv,rd,iq,rq,nv.trans nw.symm⟩⟩
  rintro ⟨i,lt⟩
  have nb := pow_ne_zero i (pr.ne_zero pos.ne')
  have rb : (c^i)^n = 1 := by rw [pow_right_comm,pr.pow_eq_one,one_pow]
  by_cases hi : i = 0
  · subst i
    obtain ⟨L,back,im,act,ph,inj⟩ := original_projection sv.simple pos pz e fx
    obtain ⟨data,Z,law⟩ := products_of_maps sw iv rd iq rq (nv.trans nw.symm)
      pos per pz nb rb fx (original_row pos ord sv.simple) im act
      (by rw [pow_zero c]; exact ph) (by rw [pow_zero c]; exact inj)
    exact ⟨⟨ordinaryRow g pos sv.simple,originalLift g,L,data,Z,law,le_rfl,fun _ =>
      ⟨LinearEquiv.refl ℂ A,fun _ => rfl,back,fun _ _ _ => rfl,fun _ _ => Iff.rfl⟩⟩,fun ne => (ne rfl).elim⟩
  obtain ⟨X,R,L,positive,_,row,im,act,ph,inj⟩ :=
    sector_row_positive hn ord sv.simple (edges i (by omega) lt)
  obtain ⟨data,Z,law⟩ := products_of_maps sw iv rd iq rq (nv.trans nw.symm)
    pos per pz nb rb fx row im act ph inj
  exact ⟨⟨X,R,L,data,Z,law,positive.le,fun eq => (hi eq).elim⟩,fun _ => positive⟩

theorem labelled_rows (sv : StronglyRational V) (sw : StronglyRational W)
    (hn : 1 < n) (ord : orderOf g = n) {c : ℂ}
    (pr : IsPrimitiveRoot c n) (oz : orderOf z = n)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (edges : ∀ i : ℕ, 0 < i → i < n → Sector n i e z (c^i)) :
    ∃ T : ReturnGrid e n, PositiveRows T ∧ T.z = z ∧ T.a = c := by
  obtain ⟨T,h,hz,ha,_⟩ := matched_rows sv sw hn ord pr oz fx edges
  exact ⟨T,h,hz,ha⟩

theorem positive_rows (sv : StronglyRational V) (sw : StronglyRational W)
    (cy : Cyclic n e) : ∃ T : ReturnGrid e n, PositiveRows T := by
  obtain ⟨hn,ord,z,c,pr,oz,fx,edges⟩ := cy
  obtain ⟨T,h,_,_⟩ := labelled_rows sv sw hn ord pr oz fx edges
  exact ⟨T,h⟩

theorem all_rows (sv : StronglyRational V) (sw : StronglyRational W)
    (cy : Cyclic n e) : Nonempty (ReturnGrid e n) :=
  ⟨(positive_rows sv sw cy).choose⟩

#print axioms matched_rows
#print axioms all_rows
end MonsterRoute.PowerSectors.Desc
end
