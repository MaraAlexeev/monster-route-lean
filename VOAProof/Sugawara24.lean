import Charges24

/-! Recover the conformal vector itself from the currents. Pair the
quadratic Casimir against an arbitrary weight-two test vector. The
result is a trace on weight one, determined by modularity. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

private theorem swap_one {x : A} (hx : x ∈ V.grading 2) (u : V.grading 1) :
    V.smul x 1 u = V.smul u 1 x := by
  rw [V.skew_mode,finsum_eq_single _ 0]
  · norm_num [sgn,Y_apply_eq_smul]
  intro j ne
  rw [Y_apply_eq_smul]
  have m := V.smul_mem_grading u.property hx (-(-(1:ℤ)-1-j)-1)
  by_cases one : j = 1
  · subst j
    norm_num at m
    rw [pow_one,show -(-(1:ℤ)-1-(1:ℕ))-1 = 2 by norm_num]
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
    rw [← e,map_smul,PreVertexAlgebra.T_vacuum,smul_zero,smul_zero,smul_zero]
  rw [V.positivity _ (by omega),Submodule.mem_bot] at m
  rw [m,map_zero,smul_zero,smul_zero]

private theorem lower_raise (sr : StronglyRational V) (v : V.grading 1) :
    V.L 1 (V.L (-1) v) = (2:ℂ) • v.val ∧ V.L 2 (V.L (-1) v) = 0 := by
  have one := sr.L_one_grading_one_eq_zero v.property
  have two : V.L 2 v = 0 := by
    have m := V.smul_mem_grading V.conformal_mem v.property (2+1)
    rwa [V.positivity _ (by decide),Submodule.mem_bot] at m
  constructor
  · have t := LinearMap.congr_fun V.L_one_L_neg_one v
    rw [LieRing.of_associative_ring_bracket] at t
    simpa only [LinearMap.sub_apply,End.mul_apply,LinearMap.smul_apply,one,map_zero,
      sub_zero,V.L_zero_grading _ v.property,Int.cast_one,one_smul] using t
  · have t := LinearMap.congr_fun (V.L_virasoro 2 (-1)) v
    rw [LieRing.of_associative_ring_bracket] at t
    norm_num [End.mul_apply,one,two] at t
    exact t

private theorem omega_low (c : V.centralCharge = 24) :
    V.L 1 V.conformalVector = 0 ∧ V.L 2 V.conformalVector = (12:ℂ) • V.vacuum := by
  have w : V.L (-2) V.vacuum = V.conformalVector := V.smul_vacuum_neg_one _
  have vac (k : ℤ) (hk : -1 ≤ k) : V.L k V.vacuum = 0 :=
    V.smul_vacuum_nonneg _ (show 0 ≤ k+1 by omega)
  have f (n : ℤ) (hn : 1 ≤ n) := LinearMap.congr_fun (V.L_virasoro n (-2)) V.vacuum
  have a := f 1 le_rfl
  have b := f 2 (by decide)
  norm_num [LieRing.of_associative_ring_bracket,End.mul_apply,c,w,vac (-1) (by decide),
    vac 0 (by decide),vac 1 (by decide),vac 2 (by decide)] at a b
  exact ⟨a,b⟩

def testAction (x : A) (hx : x ∈ V.grading 2) : End ℂ (V.grading 1) where
  toFun u := ⟨V.smul x 1 u,V.smul_mem_grading hx u.property 1⟩
  map_add' _ _ := Subtype.ext (PreVertexAlgebra.smul_add_right _ _ _ _ _)
  map_smul' _ _ := Subtype.ext (PreVertexAlgebra.smul_smul_right _ _ _ _ _)

theorem weight_two_trace (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (F : Frame V) {x : A} (hx : x ∈ V.grading 2)
    (a : ℂ) (ha : V.L 2 x = a • V.vacuum) :
    LinearMap.trace ℂ _ (testAction V x hx) = 2*a := by
  have := V.finrank 1
  let v : V.grading 1 := ⟨V.L 1 x,by have g := V.smul_mem_grading V.conformal_mem hx (1+1); rw [show (2:ℤ)+2-(1+1)-1 = 1 by decide] at g; exact g⟩
  let z := x - (2:ℂ)⁻¹ • V.L (-1) v - (a/12) • V.conformalVector
  have hz : z ∈ V.grading 2 :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (V.L_neg_one_raise v.property)))
      (Submodule.smul_mem _ _ V.conformal_mem)
  have prim (n : ℤ) (hn : 1 ≤ n) : V.L n z = 0 := by
    by_cases one : n = 1
    · subst n
      simp only [z,map_sub,map_smul,(lower_raise V sr v).1,(omega_low V c).1,smul_zero,
        inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),sub_zero]
      exact sub_self _
    by_cases two : n = 2
    · subst n
      simp only [z,map_sub,map_smul,(lower_raise V sr v).2,(omega_low V c).2,ha,smul_zero,sub_zero]
      module
    have m := V.smul_mem_grading V.conformal_mem hz (n+1)
    rwa [V.positivity _ (by omega),Submodule.mem_bot] at m
  have act (u : V.grading 1) :
      ((testAction V x hx - (a/12) • 1) u).val = V.smul z 1 u := by
    have zero : V.smul v 0 u = 0 := congrArg Subtype.val (F.comm v u)
    have w : V.smul V.conformalVector 1 u = u := by
      have e := V.L_zero_grading _ u.property
      rw [Int.cast_one,one_smul] at e
      exact e
    dsimp only [z]
    simp only [sub_eq_add_neg,← neg_smul]
    simp only [PreVertexAlgebra.smul_add_left,
      PreVertexAlgebra.smul_smul_left,← V.T_eq_Lneg1,V.smul_T_apply,sub_self,zero,
      smul_zero,add_zero,w]
    rw [neg_smul]
    rfl
  have t := primary_trace_zero V sr hol c hz prim _ act
  have dim : finrank ℂ (V.grading 1) = 24 := by rw [finrank_eq_card_basis F.b]; simp [Axis]
  rw [map_sub,map_smul,LinearMap.trace_one,smul_eq_mul,dim] at t
  push_cast at t
  linear_combination t

private theorem current_adj (sr : StronglyRational V) (B : InvariantForm V)
    (full : B.IsFullyInvariant) (u : V.grading 1) (x y : A) :
    B.form (V.smul u (-1) x) y = - B.form x (V.smul u 1 y) := by
  have t := full 1 u u.property (-1) x y
  rw [show (1:ℤ).toNat + 1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_one,pow_one,
    sr.L_one_grading_one_eq_zero u.property,PreVertexAlgebra.smul_zero_left,map_zero,smul_zero,
    add_zero,pow_zero,End.one_apply,Nat.factorial_zero,Nat.cast_zero,Nat.cast_one,inv_one,
    one_smul,show 2*(1:ℤ)-(-1)-2-0 = 1 by ring,zpow_one] at t
  simpa using t

variable {V} (F : Frame V)

def Frame.casimir : A := ∑ i, V.smul (F.b i) (-1) (F.d i)

private theorem Frame.coord_pair (i : Axis) (x : V.grading 1) :
    F.p (F.d i) x = F.b.repr x i := by
  have h : F.p (F.d i) = F.b.coord i := F.b.ext (fun j => by
    rw [F.symm,F.dual]
    rw [Basis.coord_apply,Basis.repr_self_apply])
  rw [h]; rfl

private theorem Frame.casimir_pair (sr : StronglyRational V) (B : InvariantForm V)
    (full : B.IsFullyInvariant) {x : A} (hx : x ∈ V.grading 2) :
    B.form F.casimir x = LinearMap.trace ℂ _ (testAction V x hx) * B.form V.vacuum V.vacuum := by
  rw [Frame.casimir,map_sum,LinearMap.sum_apply,LinearMap.trace_eq_matrix_trace _ F.b,
    Matrix.trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [current_adj V sr B full,← swap_one V hx]
  have t := current_adj V sr B full (F.d i) V.vacuum (testAction V x hx (F.b i))
  rw [V.smul_vacuum_neg_one,F.pair,F.coord_pair,map_smul,smul_eq_mul] at t
  change -B.form (F.d i) (testAction V x hx (F.b i)) = _
  rw [t,neg_neg,Matrix.diag_apply,LinearMap.toMatrix_apply]

/-- At full abelian rank the stress tensor is exactly the Heisenberg
stress tensor. This uses nondegeneracy over the complex numbers only. -/
theorem Frame.sugawara (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) : F.casimir = (2:ℂ) • V.conformalVector := by
  obtain ⟨B,full,rad⟩ := sr.selfDual
  let d := F.casimir - (2:ℂ) • V.conformalVector
  have hd : d ∈ V.grading 2 := Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ =>
    by simpa only [show (1:ℤ)+1-(-1)-1 = 2 by decide] using V.smul_mem_grading (F.b i).property (F.d i).property (-1))
    (Submodule.smul_mem _ _ V.conformal_mem)
  have ker : LinearMap.ker (B.form d) = ⊤ := by
    apply top_unique
    rw [← V.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun n x hx => LinearMap.mem_ker.mpr ?_
    by_cases e : n = 2
    · subst n
      have m : V.L 2 x ∈ V.grading 0 := by
        have g := V.smul_mem_grading V.conformal_mem hx (2+1); rw [show (2:ℤ)+2-(2+1)-1 = 0 by decide] at g; exact g
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
      have w : V.L (-2) V.vacuum = V.conformalVector := V.smul_vacuum_neg_one _
      have t := B.virasoro_adj (-2) V.vacuum x
      rw [w,neg_neg,← ha,map_smul,smul_eq_mul] at t
      dsimp only [d]
      rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,t,
        F.casimir_pair sr B full hx,weight_two_trace V sr hol c F hx a ha.symm]
      ring
    · exact B.orthogonal_of_ne (Ne.symm e) hd hx
  have mem : d ∈ B.leftRadical := LinearMap.mem_ker.mpr (LinearMap.ker_eq_top.mp ker)
  rw [rad,Submodule.mem_bot] at mem
  exact sub_eq_zero.mp mem

#print axioms Frame.sugawara
end MonsterRoute.Canonical
