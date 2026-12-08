import ShortPhases

/-! A map commuting with fixed modes on a single phase has to act
by a scalar there, even when no condition is put on its image. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
local notation "cell" => PowerSectors.piece s r
local notation "ξ" => (Fractional.root n)

omit [NeZero n] in
theorem project_commute (row : Row s r) (b : ℂ) {u} (fu : g u = u) (p : ℤ) (x : s.carrier) :
    projects r n b (s.twist.YM u p x) = s.twist.YM u p (projects r n b x) := by
  have eq (j : ℕ) : (r^j) (s.twist.YM u p x) = s.twist.YM u p ((r^j) x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',End.mul_apply,End.mul_apply,ih,row.lift.act,fu]
  simp only [apply_proj,map_smul,map_sum,eq]

theorem in_cell (row : Row s r) (k : Fin n) (x : s.carrier) :
    projects r n (ξ^k.val) x ∈ cell k := by
  have pr := Fractional.primitive pos
  exact End.mem_eigenspace_iff.mpr (project_phase row (pow_ne_zero _ (pr.ne_zero (NeZero.ne n)))
    (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) x)

theorem project_total (row : Row s r) (x : s.carrier) :
    ∑ k : Fin n, projects r n (ξ^k.val) x = x := by
  have all : x ∈ ⨆ j, cell j := by rw [row.split.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction (PowerSectors.piece s r)
    (motive := fun x => ∑ k : Fin n, projects r n (ξ^k.val) x = x)
    all ?_ (by simp) (by intro x y a b;simp only [map_add,sum_add_distrib,a,b])
  intro j y hy
  have pr := Fractional.primitive pos
  have ey := End.mem_eigenspace_iff.mp hy
  rw [sum_eq_single j,keeps pos (pow_ne_zero _ (pr.ne_zero (NeZero.ne n))) ey]
  · intro k _ ne
    have eq := End.mem_eigenspace_iff.mp (in_cell row k y)
    have comm (l : ℕ) : r ((r^l) y) = ξ^j.val • (r^l) y := by
      induction l with
      | zero => simpa using ey
      | succ l ih => rw [pow_succ',End.mul_apply,ih,map_smul,ih]
    have other : r (projects r n (ξ^k.val) y) = ξ^j.val • projects r n (ξ^k.val) y := by
      simp only [apply_proj,map_smul,map_sum,comm,smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_comm ((ξ^k.val)^l)⁻¹ (ξ^j.val),smul_comm (n:ℂ)⁻¹ (ξ^j.val)]
    by_contra nz
    exact ne (Fin.ext (pr.pow_inj k.isLt j.isLt (smul_left_injective ℂ nz (eq.symm.trans other))))
  simp

theorem cell_map (row : Row s r) (j : Fin n) (L : End ℂ s.carrier)
    (act : ∀ u, g u = u → ∀ l : ℤ, ∀ x ∈ cell j,
      L (s.twist.YM u (l*n) x) = s.twist.YM u (l*n) (L x))
    (x) (hx : x ∈ cell j) : L x ∈ cell j := by
  have eq : L x = projects r n (ξ^j.val) (L x) := by
    conv_lhs => rw [← project_total row (L x)]
    refine sum_eq_single j ?_ (by simp)
    intro k _ ne
    let B := (projects r n (ξ^k.val)).comp L
    have z := row.distinct j k (Ne.symm ne) B (fun y _ => in_cell row k (L y))
      (by intro u fu l y hy; simp only [B,LinearMap.comp_apply,act u fu l y hy,project_commute row _ fu])
    exact z hx
  rw [eq]
  exact in_cell row j _

theorem cell_scalar (row : Row s r) (per : g^n = 1) (j : Fin n) (L : End ℂ s.carrier)
    (act : ∀ u, g u = u → ∀ l : ℤ, ∀ x ∈ cell j,
      L (s.twist.YM u (l*n) x) = s.twist.YM u (l*n) (L x)) :
    ∃ c : ℂ, ∀ x ∈ cell j, L x = c • x := by
  have pr := Fractional.primitive pos
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (row.live j)
  obtain ⟨w,y,hy,ey,ny,_⟩ := short_twisted pos per row (pow_ne_zero j.val (pr.ne_zero (NeZero.ne n)))
    (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) (End.mem_eigenspace_iff.mp hx) nx
  let E := s.twist.weight w ⊓ cell j
  let _ : FiniteDimensional ℂ (s.twist.weight w) := s.twist.finrank w
  let _ : FiniteDimensional ℂ E := FiniteDimensional.of_injective
    (Submodule.inclusion (show E ≤ s.twist.weight w from inf_le_left)) (Submodule.inclusion_injective _)
  have mem : y ∈ E := ⟨hy,End.mem_eigenspace_iff.mpr ey⟩
  let _ : Nontrivial E := ⟨⟨⟨y,mem⟩,0,fun e => ny (congrArg Subtype.val e)⟩⟩
  have stable : ∀ v ∈ E, L v ∈ E := by
    intro v hv
    refine ⟨?_,cell_map row j L act v hv.2⟩
    change L v ∈ s.twist.weight w
    rw [Fractional.weight_iff,show (n:ℤ) = 1*n from (one_mul _).symm,← act _ g.map_omega 1 v hv.2,one_mul,s.twist.L0_weight _ _ hv.1,map_smul]
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (L.restrict stable)
  obtain ⟨v,hv,nv⟩ := hc.exists_hasEigenvector
  have ev : L v.val = c • v.val := congrArg Subtype.val (End.mem_eigenspace_iff.mp hv)
  have inc := row.generate j v.val v.property.2 (fun e => nv (Subtype.ext e)) (L.eigenspace c)
    (by intro u fu l;rw [End.mem_eigenspace_iff,act u fu l _ v.property.2,ev,map_smul])
  exact ⟨c,fun _ h => End.mem_eigenspace_iff.mp (inc h)⟩

#print axioms project_total
#print axioms cell_scalar
end MonsterRoute.Opposite
end
