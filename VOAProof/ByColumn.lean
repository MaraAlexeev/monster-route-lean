import ReturnWeights
import SectorReturns

/-! Prove additive identities on a rectangle one weight at a time.
This lets us control support even when the inputs mix many weights. -/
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


theorem by_column (pos : 0 < n) (row : Row s r) (na : a ≠ 0) (ra : a^n = 1)
    (R : s.carrier → Prop)
    (hom : ∀ h x, x ∈ s.twist.weight h → r x = a • x → R x)
    (add : ∀ x w, R x → R w → R (x+w)) {x} (hx : r x = a • x) : R x := by
  have all : x ∈ ⨆ h, s.twist.weight h := by
    rw [s.twist.isInternal.submodule_iSup_eq_top]; trivial
  rw [← keeps pos na hx]
  exact Submodule.iSup_induction s.twist.weight (motive := fun u => R (projects r n a u)) all
    (fun h w hw => hom h _ (project_weight row hw) (project_phase row na ra w))
    (by rw [map_zero]; exact hom 0 0 (Submodule.zero_mem _) (by simp))
    (fun _ _ h k => by rw [map_add]; exact add _ _ h k)

theorem on_rectangle (pos : 0 < n) (row : Row s r) (na : a ≠ 0) (ra : a^n = 1)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (R : B → s.carrier → Prop)
    (hom : ∀ m h y x, y ∈ W.grading m → x ∈ s.twist.weight h →
      y ∈ part z b⁻¹ → r x = a • x → R y x)
    (left : ∀ y w x, R y x → R w x → R (y+w) x)
    (right : ∀ y x v, R y x → R y v → R y (x+v))
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) : R y x := by
  refine by_part pos pz (inv_ne_zero nb) (by rw [inv_pow,rb,inv_one]) (fun u => R u x)
    (fun m u mu bu => ?_) (fun _ _ => left _ _ x) hy
  exact by_column pos row na ra (R u) (fun h w hw aw => hom m h u w mu hw bu aw) (right u) hx

/-- Possible support, including for inhomogeneous vectors, lies in a
single coset of the integers whenever the column weights do. -/
theorem support_from_weights {e : ExtendsFixed g W} (pos : 0 < n)
    (row : Row s r) (na : a ≠ 0) (ra : a^n = 1)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) {q : ℂ} (live : Z.val q y x ≠ 0) :
    ∃ (m : ℤ) (h : ℂ) (w : s.carrier) (d : ℕ),
      w ∈ s.twist.weight h ∧ r w = a • w ∧ w ≠ 0 ∧ q = (m:ℂ)+h-d-1 := by
  by_contra no
  apply live
  refine on_rectangle pos row na ra pz nb rb (fun u v => Z.val q u v = 0) ?_
    (fun _ _ _ u v => by rw [map_add,LinearMap.add_apply,u,v,add_zero])
    (fun _ _ _ u v => by rw [map_add,u,v,add_zero]) hy hx
  intro m h u w mu hw _ aw
  by_cases nw : w = 0
  · rw [nw,map_zero]
  rw [return_read Z mu hw (fun d => Z.val ((m:ℂ)+h-d-1) u w) (fun _ => rfl) q,readAt,dite_eq_right]
  rintro ⟨d,hd⟩
  exact no ⟨m,h,w,d,hw,aw,nw,by rw [← hd]; ring⟩

#print axioms on_rectangle
#print axioms support_from_weights
end MonsterRoute.PowerSectors.Desc
end
