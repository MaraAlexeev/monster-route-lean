import FirstAxis
import MiddleReading
import SilentPairs

/-! The other direction. A destination state in row i acts on the
original algebra with values in the full twist. The same operator
works on every column. -/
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


open VOA.LogTensor VOA.LogSkew
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

def AxisData.forwardHom (axis : AxisData e z b s r P pos H) :
    (along e).toWeakModule.Hom (fixedRow s pos).toWeakModule where
  toLinearMap := P
  map_act := by
    intro u j w
    change P (W.smul (e.f u) j w) = mode (restrictedY s u) j (P w)
    rw [axis.act,restricted_mode,mul_comm (n:ℤ)]

def outgoing (axis : AxisData e z b s r P pos H) (per : g^n = 1) (p : ℤ) :
    IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos) :=
  ordEquiv _ _ _ (precompose axis.forwardHom (ident _) (omegaEquiv _ _ _ p (horizontalIO s pos per)))

include pos per in
theorem horizontal_live (sv : V.IsSimple) (row : Row s r) (j : Fin n)
    {v x} (av : v ∈ part g (Fractional.root n^j.val)) (nv : v ≠ 0)
    (fx : r x = x) (nx : x ≠ 0) :
    ∃ k, s.twist.YM v k x ≠ 0 := by
  by_contra! no
  let Y := ordEquiv (fixedSource g) (fixedRow s pos) (fixedRow s pos) (horizontalIO s pos per)
  have silent (q : ℂ) : Y.val q v x = 0 := by
    change horizontal s q v x = 0
    by_cases hit : ∃ k : ℤ, q = (k:ℂ)/n
    · obtain ⟨k,rfl⟩ := hit
      rw [on_grid pos,no]
    · rw [horizontal,dite_eq_right hit]
      rfl
  have pr := Fractional.primitive pos
  have na := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have ra : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  have all (k : ℤ) : part g (Fractional.root n^j.val) ≤ ((Y.val ((k:ℂ)/n)).flip x).ker := by
    rw [← one_mul (Fractional.root n^j.val)]
    apply phase_span sv pos per one_ne_zero na (one_pow n) av nv
    intro u hu l
    exact silent_left Y silent ⟨u,fixed_mem g (fixed.mp hu)⟩ l _
  apply row.live j
  apply eq_bot_iff.mpr
  unfold piece
  rw [← mul_one (Fractional.root n ^ j.val),
    ← across pos per row.lift na one_ne_zero ra
      (End.mem_eigenspace_iff.mpr (show r x = (1:ℂ) • x by rw [fx,one_smul])) nx]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,k,rfl⟩
  have t : horizontal s ((k:ℂ)/n) u x = 0 := all k hu
  rw [on_grid pos] at t
  exact (Submodule.mem_bot ℂ).mpr t

theorem outgoing_live (sv : V.IsSimple) (p : ℤ) (j : Fin n)
    {w v} (bw : w ∈ part z b) (nw : w ≠ 0)
    (av : v ∈ part g (Fractional.root n^j.val)) (nv : v ≠ 0) :
    ∃ q, (outgoing axis per p).val q w v ≠ 0 := by
  have nx : P w ≠ 0 := fun h => nw (by rw [← axis.back w bw,h,map_zero])
  obtain ⟨k,ne⟩ := horizontal_live (pos := pos) per sv axis.pass.row j av nv (axis.neutral w) nx
  have t : (horizontalIO s pos per).val ((k:ℂ)/n) 0 v (P w) ≠ 0 := by
    change horizontal s ((k:ℂ)/n) v (P w) ≠ 0
    rwa [on_grid pos]
  obtain ⟨q,l,nz⟩ := skew_live _ p t
  obtain ⟨u,nu⟩ := ordinary_pair (fixedSource g) _ nz
  exact ⟨u,nu⟩

theorem outgoing_support (p : ℤ) {w v} (av : v ∈ part g a) {q}
    (nz : (outgoing axis per p).val q w v ≠ 0) :
    r ((outgoing axis per p).val q w v) = a • (outgoing axis per p).val q w v ∧
    ∃ k : ℤ, q = (k:ℂ)/n := by
  let X := fixedRow s pos
  let Y := horizontalIO s pos per
  obtain ⟨K,hK⟩ := Y.property.truncation v (P w) q
  have val : (outgoing axis per p).val q w v =
      omegaPhase p q • ∑ j ∈ range K.toNat, sc j •
        (Lm1 X.toWeakModule ^ j) (horizontal s (q+j) v (P w)) := by
    change (omegaEquiv _ _ _ p Y).val q 0 (P w) v = _
    rw [skew_plain Y p (fun _ _ => rfl),
      Y.property.skewK_eq_sum _ _ _ _ _ K.toNat (fun j hj => by simpa using hK j (by omega) 0)]
    rfl
  have grid : ∃ k : ℤ, q = (k:ℂ)/n := by
    by_contra miss
    apply nz
    rw [val]
    have zero (j : ℕ) : horizontal s (q+j) = 0 := by
      simpa only [Int.cast_natCast] using off_step (s := s) pos miss (j:ℤ)
    simp [zero]
  refine ⟨End.mem_eigenspace_iff.mp ?_,grid⟩
  obtain ⟨k,rfl⟩ := grid
  have trans (x : s.carrier) :
      r (Lm1 X.toWeakModule x) = Lm1 X.toWeakModule (r x) := by
    change r (mode (restrictedY s (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 x) =
      mode (restrictedY s (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 (r x)
    rw [restricted_mode,axis.pass.row.lift.act]
    change s.twist.YM (g V.conformalVector) _ _ = s.twist.YM V.conformalVector _ _
    rw [g.map_omega]
  have stays (j : ℕ) (x : s.carrier) (hx : r x = a • x) :
      r ((Lm1 X.toWeakModule ^ j) x) = a • (Lm1 X.toWeakModule ^ j) x := by
    induction j with
    | zero => simpa
    | succ j ih => rw [pow_succ',End.mul_apply,trans,ih,map_smul]
  rw [val]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply End.mem_eigenspace_iff.mpr
  apply stays
  rw [← Int.cast_natCast j,on_step pos,axis.pass.row.lift.act,mem.mp av,axis.neutral,
    map_smul]
  rfl

#print axioms outgoing_live
#print axioms outgoing_support
end MonsterRoute.PowerSectors.Desc
end
