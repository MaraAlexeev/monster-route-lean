import FixedPowerModule
import MixedJacobi

/-! The inverse to the column projection extends to a module map.
Average onto column zero before taking the inverse. -/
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


def along (e : Inclusion V W) : OrdVModule V B where
  YM := W.Y.comp e.f
  vacuum_YM := by rw [LinearMap.comp_apply,e.hom.map_vacuum,W.vacuum_Y]
  truncation := fun _ _ => W.regularity _ _
  jacobi := by
    intro u v x l m n
    simp only [LinearMap.comp_apply,e.hom.map_smul]
    exact W.jacobi _ _ _ _ _ _
  weight := adjWeight W
  isInternal := (adjointModule W).isInternal
  L0_weight := by
    intro a x hx
    rw [LinearMap.comp_apply,e.conformal]
    exact (adjointModule W).L0_weight a x hx
  finrank := (adjointModule W).finrank
  boundedBelow := (adjointModule W).boundedBelow

theorem fixed_average (row : Row s r) (x : s.carrier) :
    r (projects r n 1 x) = projects r n 1 x := by
  simp only [apply_proj,one_pow,inv_one,one_smul,map_smul,map_sum]
  congr 1
  have u := (sum_range_succ' (fun j => (r^j) x) n).symm.trans
    (sum_range_succ (fun j => (r^j) x) n)
  rw [row.lift.period,pow_zero] at u
  simpa only [pow_succ',End.mul_apply] using add_right_cancel u

theorem fixed_commute (row : Row s r) {u} (fu : g u = u) (p : ℤ) (x : s.carrier) :
    projects r n 1 (s.twist.YM u p x) = s.twist.YM u p (projects r n 1 x) := by
  have eq (j : ℕ) : (r^j) (s.twist.YM u p x) = s.twist.YM u p ((r^j) x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',End.mul_apply,End.mul_apply,ih,row.lift.act,fu]
  simp only [apply_proj,map_smul,map_sum,eq]

theorem column_hom {e : ExtendsFixed g W} (pos : 0 < n) (pz : z^n = 1)
    (nb : b ≠ 0) (rb : b^n = 1) (row : Row s r)
    (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (act : ∀ u j x, P (W.smul (e.f u) j x) = s.twist.YM u.val ((n:ℤ)*j) (P x))
    (ph : ∀ w, P (z w) = b • P w)
    (inj : ∀ w, z w = b • w → P w = 0 → w = 0)
    (fix : ∀ u, z (e.f u) = e.f u) :
    ∃ H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule,
      (∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x) ∧
      ∀ x ∈ LinearMap.range P, P (H.toLinearMap x) = x := by
  obtain ⟨back,inv,left⟩ := column_inverse (s := s) pos pz nb rb ph inj
  have inP (x) : projects r n 1 x ∈ LinearMap.range P := by
    rw [im,piece,End.mem_eigenspace_iff]
    simpa using fixed_average row x
  let H := back.comp (projects r n 1)
  have hom : ∀ u p x, H ((fixedRow s pos).toWeakModule.act u p x) =
      (along e).toWeakModule.act u p (H x) := by
    intro u p x
    have fu := u.property g (Subgroup.mem_zpowers g)
    have bw := (inv _ (inP x)).1
    have eq := (inv _ (inP x)).2
    have cl : W.smul (e.f u) p (back (projects r n 1 x)) ∈ part z b := by
      apply mem.mpr
      rw [z.map_smul',fix,mem.mp bw,PreVertexAlgebra.smul_smul_right]
    change back (projects r n 1 (mode (restrictedY s u) p x)) =
      W.smul (e.f u) p (back (projects r n 1 x))
    rw [restricted_mode,fixed_commute row fu,← left _ cl,act,eq,mul_comm (n:ℤ)]
  refine ⟨⟨H,hom⟩,fun x => inv _ (inP x),fun x hx => (inv _ (inP x)).2.trans ?_⟩
  rw [im,piece,End.mem_eigenspace_iff] at hx
  exact keeps pos one_ne_zero (by simpa using hx)

#print axioms column_hom
end MonsterRoute.PowerSectors.Desc
end
