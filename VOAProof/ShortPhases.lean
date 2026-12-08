import DescendantSeries

/-! Quasi-primary representatives in each occupied phase. -/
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


theorem project_phase (row : Row s r) (na : a ≠ 0) (ra : a^n = 1) (x : s.carrier) :
    r (projects r n a x) = a • projects r n a x := by
  let f := fun j : ℕ => (a^j)⁻¹ • (r^j) x
  have eq : ∑ j ∈ range n, f (j+1) = ∑ j ∈ range n, f j := by
    have h := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
    rw [show f n = f 0 by simp [f,ra,row.lift.period]] at h
    exact add_right_cancel h
  rw [apply_proj,map_smul,smul_comm a]
  congr 1
  change r (∑ j ∈ range n, f j) = a • ∑ j ∈ range n, f j
  rw [map_sum,← eq,smul_sum]
  apply sum_congr rfl
  intro j _
  dsimp [f]
  rw [map_smul,pow_succ' r,End.mul_apply,smul_smul,pow_succ,mul_inv,← mul_assoc,mul_comm a,
    mul_assoc,mul_inv_cancel₀ na,mul_one]

theorem project_weight (row : Row s r) {x h} (wx : x ∈ s.twist.weight h) :
    projects r n a x ∈ s.twist.weight h := by
  rw [apply_proj]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j hj
  clear hj
  apply Submodule.smul_mem
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',End.mul_apply,Fractional.weight_iff]
    rw [← g.map_omega,← row.lift.act,s.twist.L0_weight _ _ ih,map_smul]

private theorem last_power {M : Type} [AddCommGroup M] [Module ℂ M] (L : End ℂ M)
    {x : M} (nx : x ≠ 0) (stop : ∃ j : ℕ, (L^j) x = 0) :
    ∃ j : ℕ, (L^j) x ≠ 0 ∧ L ((L^j) x) = 0 := by
  classical
  have e := Nat.find_spec stop
  have pos : 0 < Nat.find stop := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,End.one_apply] at e
    exact nx e
  refine ⟨Nat.find stop-1,Nat.find_min stop (by omega),?_⟩
  rw [← End.mul_apply,← pow_succ',Nat.sub_add_cancel pos,e]

theorem short_ordinary (pos : 0 < n) (per : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {y} (hy : y ∈ part z b) (ny : y ≠ 0) :
    ∃ m v, v ∈ W.grading m ∧ v ∈ part z b ∧ v ≠ 0 ∧ W.L 1 v = 0 := by
  have live : ∃ d v, v ∈ W.grading d ∧ v ∈ part z b ∧ v ≠ 0 := by
    by_contra! no
    exact ny (by_part pos per nb rb (fun v => v = 0) no (fun _ _ e f => by rw [e,f,add_zero]) hy)
  obtain ⟨d,v,dv,bv,nv⟩ := live
  obtain ⟨j,nj,zj⟩ := last_power (W.L 1) nv
    ⟨d.toNat+1,W.L_one_pow_eq_zero dv (by omega)⟩
  exact ⟨_,_,W.L_one_pow_mem dv j,L_phase 1 bv j,nj,zj⟩

theorem short_twisted (pos : 0 < n) (per : g^n = 1) (row : Row s r)
    (na : a ≠ 0) (ra : a^n = 1) {x} (hx : r x = a • x) (nx : x ≠ 0) :
    ∃ h w, w ∈ s.twist.weight h ∧ r w = a • w ∧ w ≠ 0 ∧ lower s w = 0 := by
  have live : ∃ h v, v ∈ s.twist.weight h ∧ projects r n a v ≠ 0 := by
    by_contra! no
    have mem : x ∈ ⨆ h, s.twist.weight h := by
      rw [s.twist.isInternal.submodule_iSup_eq_top]; trivial
    have le : (⨆ h, s.twist.weight h) ≤ (projects r n a).ker :=
      iSup_le fun h v hv => no h v hv
    exact nx ((keeps pos na hx).symm.trans (le mem))
  obtain ⟨h,v,hv,nv⟩ := live
  obtain ⟨N,_,cut⟩ := lower_cut (s := s) pos per h
  have wt := project_weight (a := a) row hv
  obtain ⟨j,nj,zj⟩ := last_power (lower s) nv ⟨N,cut _ wt N le_rfl⟩
  exact ⟨_,_,lower_grade pos per wt j,lower_phase row (project_phase row na ra v) j,nj,zj⟩

#print axioms short_ordinary
#print axioms short_twisted
end MonsterRoute.PowerSectors.Desc
end
