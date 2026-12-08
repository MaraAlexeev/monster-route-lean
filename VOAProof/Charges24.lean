import GroundStates

/-! The actual simultaneous charges at weight two span the entire dual
of the current space. We do not assume that zero modes are diagonalizable.
A nonzero charge forces the eigenvector into the oscillator ground space. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def charges : Set (Dual ℂ (V.grading 1)) :=
  {χ | χ ≠ 0 ∧ ∃ x : V.grading 2, x ∈ ground V ∧ x ≠ 0 ∧
    ∀ u : V.grading 1, V.smul u 0 x = χ u • x.val}

private theorem charged_ground (F : Frame V) (u : V.grading 1) (x : V.grading 2)
    (a : ℂ) (ne : a ≠ 0) (eig : V.smul u 0 x = a • x.val) : x ∈ ground V := by
  intro v n hn
  have m := V.smul_mem_grading v.property x.property n
  have kill : V.smul u 0 (V.smul v n x) = 0 := by
    by_cases one : n = 1
    · subst n
      rw [show (1:ℤ)+2-1-1 = 1 by decide] at m
      exact congrArg Subtype.val (F.comm u ⟨_,m⟩)
    by_cases two : n = 2
    · subst n
      rw [show (1:ℤ)+2-2-1 = 0 by decide] at m
      obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
      rw [← h,PreVertexAlgebra.smul_smul_right,V.smul_vacuum_nonneg _ le_rfl,smul_zero]
    rw [V.positivity _ (by omega),Submodule.mem_bot] at m
    rw [m,PreVertexAlgebra.smul_zero_right]
  have t := F.oscillator u v 0 n x
  rw [kill,eig,PreVertexAlgebra.smul_smul_right,ite_eq_right (by omega),zero_sub,neg_eq_zero] at t
  exact (smul_eq_zero.mp t).resolve_left ne

theorem separating_charge (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (comm : Comm V) (dim : finrank ℂ (V.grading 1) = 24)
    (u : V.grading 1) (ne : u ≠ 0) : ∃ χ ∈ charges V, χ u ≠ 0 := by
  have := V.finrank 2
  obtain ⟨F⟩ := frame_exists V sr comm dim
  let D := currentRep V 2
  have commuting (v : V.grading 1) : Commute (D v) (D u) := by
    have t := D.map_lie v u
    rw [comm,map_zero,LieRing.of_associative_ring_bracket] at t
    exact sub_eq_zero.mp t.symm
  have nn : ¬ IsNilpotent (D u) := by
    intro nil
    obtain ⟨v,nz⟩ := F.separates u ne
    have z := (LinearMap.isNilpotent_trace_of_isNilpotent
      ((commuting v).isNilpotent_mul_left nil)).eq_zero
    change LinearMap.trace ℂ _ ((currentRep V 2 v).comp (currentRep V 2 u)) = 0 at z
    rw [second_trace V sr hol charge dim F.p F.pair F.symm,F.symm] at z
    exact mul_ne_zero (by norm_num : (32760:ℂ) ≠ 0) nz z
  obtain ⟨a,an,ev⟩ := exists_weight (D u) nn
  let : IsLieAbelian (V.grading 1) := ⟨comm⟩
  let := LieRingModule.compLieHom (V.grading 2) D
  let := LieModule.compLieHom (V.grading 2) D
  let E : LieSubmodule ℂ (V.grading 1) (V.grading 2) :=
    { (D u).eigenspace a with
      lie_mem := by
        intro v x hx
        apply End.mem_eigenspace_iff.mpr
        change D u (D v x) = a • D v x
        have e := LinearMap.congr_fun (commuting v).eq x
        change D v (D u x) = D u (D v x) at e
        rw [← e,End.mem_eigenspace_iff.mp hx,map_smul] }
  obtain ⟨y,hy,yn⟩ := ev.exists_hasEigenvector
  have : Nontrivial E := nontrivial_of_ne (⟨y,hy⟩ : E) 0 (fun h => yn (congrArg Subtype.val h))
  obtain ⟨χ,hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ (V.grading 1) E
  obtain ⟨⟨x,hx⟩,xn⟩ := exists_ne (0 : LieModule.weightSpace E χ)
  have nz : x.val ≠ 0 := fun e => xn (Subtype.ext (Subtype.ext e))
  have eig (v : V.grading 1) : D v x.val = χ v • x.val :=
    congrArg Subtype.val ((LieModule.mem_weightSpace χ x).mp hx v)
  have ex : D u x.val = a • x.val := End.mem_eigenspace_iff.mp x.property
  have eq : χ u = a := smul_left_injective ℂ nz ((eig u).symm.trans ex)
  have nzχ : χ u ≠ 0 := eq.symm ▸ an
  exact ⟨χ,⟨fun z => nzχ (by rw [z]; rfl),x.val,
    charged_ground V F u _ a an (congrArg Subtype.val ex),nz,
    fun v => congrArg Subtype.val (eig v)⟩,nzχ⟩

theorem charges_span (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (comm : Comm V) (dim : finrank ℂ (V.grading 1) = 24) :
    Submodule.span ℂ (charges V) = ⊤ := by
  have := V.finrank 1
  let S := Submodule.span ℂ (charges V)
  have z : S.dualCoannihilator = ⊥ := by
    apply le_bot_iff.mp
    intro u hu
    change u = 0
    by_contra ne
    obtain ⟨χ,hχ,nz⟩ := separating_charge V sr hol charge comm dim u ne
    exact nz ((Submodule.mem_dualCoannihilator u).mp hu χ (Submodule.subset_span hχ))
  change S = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),z]
  simp

#print axioms separating_charge
#print axioms charges_span
end MonsterRoute.Canonical
