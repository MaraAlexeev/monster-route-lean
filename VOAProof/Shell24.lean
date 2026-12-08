import OppositeCharges

/-! The shortest shell. Opposite-charge products give separating
functionals on the oscillator ground space. Their common kernel is
invariant, so Lie's theorem rules out even a hidden generalized part. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
variable (F : Frame V) {χ : Dual ℂ (V.grading 1)}

theorem Frame.shortest_iff (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) :
    χ ∈ charges V ↔ χ ∈ spectrum V ∧ F.normSq χ = 4 := by
  refine ⟨fun h => ⟨charge_mem V h,F.charge_norm_four sr hol c h⟩,?_⟩
  rintro ⟨⟨n,x,m,nz,g⟩,e⟩
  have t := F.norm_of_ground sr hol c m nz g.kill χ g.eig
  have n2 : n = 2 := by
    have z : (n:ℂ) = 2 := by linear_combination (e-t)/2
    exact_mod_cast z
  subst n
  refine ⟨fun z => ?_,⟨x,m⟩,g.kill,fun h => nz (congrArg Subtype.val h),g.eig⟩
  simp [z,Frame.normSq] at e

include F in
theorem Frame.opposite (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (h : χ ∈ charges V) : -χ ∈ charges V := by
  refine (F.shortest_iff sr hol c).mpr ⟨spectrum_neg F sr (charge_mem V h),?_⟩
  simpa [Frame.normSq] using F.charge_norm_four sr hol c h

private def evalTop (y : V.grading 2) : V.grading 2 →ₗ[ℂ] ℂ :=
  F.value.comp ((mode (V.Y (y:A)) 3).comp (V.grading 2).subtype)

private theorem top_scalar (y x : V.grading 2) :
    V.smul y 3 x = evalTop F y x • V.vacuum := by
  have m := V.smul_mem_grading y.property x.property 3
  rw [show (2:ℤ)+2-3-1 = 0 by decide] at m
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
  change V.smul y 3 x = F.value (V.smul y 3 x) • V.vacuum
  rw [← e,map_smul,F.unit,smul_eq_mul,mul_one]

private theorem top_nonzero (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) {y x : V.grading 2}
    (yn : y.val ≠ 0) (hy : Highest V (-χ) y) (xn : x.val ≠ 0) (hx : Highest V χ x) :
    evalTop F y x ≠ 0 := by
  obtain ⟨k,nz,_,g⟩ := leading_product sr hy hx yn xn
  have t := F.norm_of_ground sr hol c (V.smul_mem_grading y.property x.property k)
    nz g.kill _ g.eig
  simp [Frame.normSq] at t
  have eq : k = 3 := by
    have z : (k:ℂ) = 3 := by linear_combination -t
    exact_mod_cast z
  subst k
  exact fun h => nz (by rw [top_scalar F,h,zero_smul])

private theorem eval_eigen {y : V.grading 2} (hy : Highest V (-χ) y)
    (u : V.grading 1) (x : V.grading 2) :
    evalTop F y (currentRep V 2 u x) = χ u * evalTop F y x := by
  have t : V.smul u 0 (V.smul y 3 x) - V.smul y 3 (currentRep V 2 u x) =
      V.smul (V.smul u 0 y) 3 x := V.zeroMode_isDerivation u y x 3
  rw [hy.eig,PreVertexAlgebra.smul_smul_left,top_scalar F y x,
    top_scalar F y (currentRep V 2 u x),PreVertexAlgebra.smul_smul_right,
    V.smul_vacuum_nonneg _ le_rfl,smul_zero,zero_sub,LinearMap.neg_apply,neg_smul,
    neg_inj,smul_smul] at t
  exact smul_left_injective ℂ (fun z => one_ne_zero (F.unit.symm.trans (by rw [z,map_zero]))) t

include F in
private theorem ground_stable (u : V.grading 1) (x : V.grading 2) (h : x ∈ ground V) :
    currentRep V 2 u x ∈ ground V := by
  intro v k pos
  have t := F.oscillator v u k 0 x
  rw [ite_eq_right (by omega),sub_eq_zero,h v k pos,PreVertexAlgebra.smul_zero_right] at t
  exact t

private theorem separates_ground (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24)
    (y : charges V → V.grading 2) (yn : ∀ i, (y i).val ≠ 0)
    (hy : ∀ i, Highest V (-i.val) (y i)) (x : V.grading 2) (hx : x ∈ ground V)
    (zero : ∀ i, evalTop F (y i) x = 0) : x = 0 := by
  have := V.finrank 2
  let : IsLieAbelian (V.grading 1) := ⟨F.comm⟩
  let := LieRingModule.compLieHom (V.grading 2) (currentRep V 2)
  let := LieModule.compLieHom (V.grading 2) (currentRep V 2)
  let K : LieSubmodule ℂ (V.grading 1) (V.grading 2) :=
    { (ground V ⊓ LinearMap.ker (LinearMap.pi fun i => evalTop F (y i)) : Submodule ℂ (V.grading 2)) with
      lie_mem := by
        intro u z h
        refine ⟨ground_stable F u z h.1,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
        change evalTop F (y i) (currentRep V 2 u z) = 0
        have e : evalTop F (y i) z = 0 := congrFun (LinearMap.mem_ker.mp h.2) i
        rw [eval_eigen F (hy i),e,mul_zero] }
  by_contra ne
  have m : x ∈ K := ⟨hx,LinearMap.mem_ker.mpr (funext zero)⟩
  have : Nontrivial K := nontrivial_of_ne (⟨x,m⟩ : K) 0 (fun h => ne (congrArg Subtype.val h))
  obtain ⟨a,ha⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ (V.grading 1) K
  obtain ⟨⟨z,hz⟩,zn⟩ := exists_ne (0 : LieModule.weightSpace K a)
  have nz : z.val.val ≠ 0 := fun e => zn (Subtype.ext (Subtype.ext (Subtype.ext e)))
  have g : Highest V a z.val := ⟨z.property.1,fun u =>
    congrArg (fun b : K => b.val.val) ((LieModule.mem_weightSpace a z).mp hz u)⟩
  have an : a ≠ 0 := by
    intro e
    have t := F.norm_of_ground sr hol c z.val.property nz g.kill a g.eig
    norm_num [e,Frame.normSq] at t
  let i : charges V := ⟨a,an,z.val,g.kill,fun e => nz (congrArg Subtype.val e),g.eig⟩
  exact top_nonzero F sr hol c (yn i) (hy i) nz g
    (congrFun (LinearMap.mem_ker.mp z.property.2) i)

private theorem basis_by_tests {I M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (v : I → M) (f : I → M →ₗ[ℂ] ℂ) (diag : ∀ i, f i (v i) ≠ 0)
    (off : ∀ i j, i ≠ j → f i (v j) = 0)
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ b : Basis I ℂ M, ∀ i, b i = v i := by
  classical
  have li : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g h i hi
    have t := congrArg (f i) h
    rw [map_sum,Finset.sum_eq_single_of_mem i hi (by
      intro j _ ne
      rw [map_smul,off i j ne.symm,smul_zero]),map_smul,smul_eq_mul,map_zero] at t
    exact (mul_eq_zero.mp t).resolve_right (diag i)
  let := li.finite_of_isNoetherian
  let := Fintype.ofFinite I
  have spans : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    let a := fun i => f i x / f i (v i)
    have e : x = ∑ i, a i • v i := by
      apply sub_eq_zero.mp
      apply sep
      intro i
      rw [map_sub,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (by
        intro j _ ne
        rw [map_smul,off i j ne.symm,smul_zero]),map_smul,smul_eq_mul,
        div_mul_cancel₀ _ (diag i),sub_self]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨Basis.mk li spans,fun i => Basis.mk_apply li spans i⟩

include F in
/-- Every shortest charge occurs exactly once. These are actual
simultaneous eigenvectors, forming a basis of the entire ground space. -/
theorem Frame.shell_basis (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) :
    ∃ b : Basis (charges V) ℂ (ground V), ∀ i, Highest V i.val (b i).val := by
  have := V.finrank 2
  have witness (i : charges V) : ∃ x : ground V, x.val.val ≠ 0 ∧ Highest V i.val x.val := by
    obtain ⟨_,x,k,nz,e⟩ := i.property
    exact ⟨⟨x,k⟩,fun z => nz (Subtype.ext z),k,e⟩
  choose v vn hv using witness
  let neg := fun i : charges V => (⟨-i.val,F.opposite sr hol c i.property⟩ : charges V)
  let y := fun i => (v (neg i)).val
  let f := fun i => (evalTop F (y i)).comp (ground V).subtype
  have diag (i) : f i (v i) ≠ 0 :=
    top_nonzero F sr hol c (vn (neg i)) (hv (neg i)) (vn i) (hv i)
  have off (i j) (ne : i ≠ j) : f i (v j) = 0 := by
    by_contra nz
    apply ne
    apply Subtype.ext
    ext u
    have t := eval_eigen F (χ := i.val) (y := y i) (hv (neg i)) u (v j).val
    have e : currentRep V 2 u (v j).val = j.val u • (v j).val := Subtype.ext ((hv j).eig u)
    rw [e,map_smul,smul_eq_mul] at t
    exact mul_right_cancel₀ nz t.symm
  have sep (x) (h : ∀ i, f i x = 0) : x = 0 :=
    Subtype.ext (separates_ground F sr hol c y (fun i => vn (neg i)) (fun i => hv (neg i))
      x.val x.property h)
  obtain ⟨b,e⟩ := basis_by_tests v f diag off sep
  exact ⟨b,fun i => by rw [e]; exact hv i⟩

theorem shortest_count (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (comm : Comm V) (dim : finrank ℂ (V.grading 1) = 24) :
    Nat.card (charges V) = 196560 := by
  have := V.finrank 2
  obtain ⟨G⟩ := frame_exists V sr comm dim
  obtain ⟨b,_⟩ := G.shell_basis sr hol c
  let := b.linearIndependent.finite_of_isNoetherian
  let := Fintype.ofFinite (charges V)
  rw [Nat.card_eq_fintype_card,← finrank_eq_card_basis b,ground_count sr hol c comm dim]

#print axioms Frame.shortest_iff
#print axioms Frame.shell_basis
#print axioms shortest_count

/-- The actual charges across all grades form an additive group. -/
def Frame.chargeGroup (sr : StronglyRational V) : AddSubgroup (Dual ℂ (V.grading 1)) where
  carrier := spectrum V
  zero_mem' := by
    refine ⟨0,V.vacuum,V.vacuum_mem,sr.toStronglyFinite.vacuum_ne_zero,?_,?_⟩
    · exact fun u _ pos => V.smul_vacuum_nonneg u pos.le
    · intro u
      rw [V.smul_vacuum_nonneg _ le_rfl,LinearMap.zero_apply,zero_smul]
  add_mem' := spectrum_add sr
  neg_mem' := spectrum_neg F sr

private theorem Frame.parallelogram (a b : Dual ℂ (V.grading 1)) :
    F.normSq (a+b) + F.normSq (a + -b) = 2 * (F.normSq a + F.normSq b) := by
  simp only [Frame.normSq,LinearMap.add_apply,LinearMap.neg_apply,← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The five possible pairings between distinct, nonopposite shortest charges. -/
theorem Frame.shell_pair (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) {a b} (ha : a ∈ charges V) (hb : b ∈ charges V)
    (diff : a ≠ b) (opp : a ≠ -b) :
    F.innerCharge a b ∈ ({-2,-1,0,1,2} : Set ℂ) := by
  have x := F.charge_norm_four sr hol c ha
  have y := F.charge_norm_four sr hol c hb
  have u := charge_mem V ha
  have v := charge_mem V hb
  obtain ⟨m,hm,p⟩ := F.even_minimum sr hol c (spectrum_add sr u v)
    (fun e => opp (eq_neg_of_add_eq_zero_left e))
  obtain ⟨n,hn,q⟩ := F.even_minimum sr hol c (spectrum_add sr u (spectrum_neg F sr v))
    (fun e => diff (sub_eq_zero.mp e))
  have eight : m + n = 8 := by
    have t : (m:ℂ) + n = 8 := by
      have r := F.parallelogram a b
      rw [p,q,x,y] at r
      linear_combination r/2
    exact_mod_cast t
  rw [Frame.innerCharge,p,x,y]
  have le : m ≤ 6 := by omega
  interval_cases m <;> norm_num

#print axioms Frame.chargeGroup
#print axioms Frame.shell_pair
end MonsterRoute.Canonical
