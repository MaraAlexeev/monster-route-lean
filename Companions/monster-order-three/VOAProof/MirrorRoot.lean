import ChargeSymmetry

/-! The rank-one case of the current reflection. The existing rank-two
argument requires a nonzero second norm. Here the perpendicular current
is zero, and quietness makes the centralizer a line. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra VOA.Classification.COne.DMCOne Module Products Canonical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {A C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    {W : VertexOperatorAlgebra A} {R : VertexOperatorAlgebra C}
    {h : W.grading 1}

theorem line (D : Core h 0 R) (quiet : R.grading 1 = ⊥) (hh : W.smul h 1 h ≠ 0)
    (x : W.grading 1) (hx : ⁅h,x⁆ = 0) : ∃ a : ℂ, x = a • h := by
  have m (v : W.grading 1) : ∃ a : ℂ, a • W.vacuum = W.smul h 1 v := by
    have s : W.smul h 1 v ∈ W.grading 0 := W.smul_mem_grading h.property v.property 1
    rwa [W.vacuum_grade,Submodule.mem_span_singleton] at s
  obtain ⟨b,hb⟩ := m h
  obtain ⟨c,hc⟩ := m x
  have nz : b ≠ 0 := fun z => hh (by rw [← hb,z,zero_smul])
  let y := x - (c/b) • h
  refine ⟨c/b,sub_eq_zero.mp (D.no_current quiet y ?_)⟩
  intro i hi
  simp only [ite_self,zero_smul]
  refine ⟨?_,W.smul_zero_left _ _⟩
  rcases eq_or_ne i 0 with rfl|ne
  · exact congrArg Subtype.val (show ⁅h,y⁆ = 0 by simp [y,lie_sub,lie_smul,hx])
  rcases eq_or_ne i 1 with rfl|nt
  · change W.smul h 1 (x.val - (c/b) • h.val) = 0
    rw [sub_eq_add_neg,← neg_smul,W.smul_add_right,W.smul_smul_right,← hc,← hb,
      neg_smul,smul_smul,div_mul_cancel₀ _ nz,add_neg_cancel]
  have s := W.smul_mem_grading h.property y.property i
  rwa [W.positivity (1+1-i-1) (by omega),Submodule.mem_bot] at s

/-- The extension need only be self-dual. The argument combines the
normalized form calculation in Killing24 with the charge selection in
OppositePartner, omitting the rationality assumption of those lemmas. -/
theorem partner (dual : W.SelfDual) (sp : Submodule.span ℂ {x | Charged h 0 x} = ⊤)
    (e : W.grading 1) (ne : e ≠ 0) (he : ⁅h,e⁆ = (2:ℂ) • e) :
    ∃ f : W.grading 1, ⁅h,f⁆ = (-2:ℂ) • f ∧ W.smul e 1 f ≠ 0 := by
  have nz : W.vacuum ≠ 0 := by
    intro z
    have eq := W.smul_vacuum_neg_one e.val
    rw [z,W.smul_zero_right] at eq
    exact ne (Subtype.ext eq.symm)
  obtain ⟨B,full,rad⟩ := dual
  let a := B.form W.vacuum W.vacuum
  have an : a ≠ 0 := form_vacuum_ne_zero_of_leftRadical_eq_bot nz rad
  let D := InvariantForm.scale a⁻¹ B
  have normal : D.Normalized := by
    rw [InvariantForm.Normalized,InvariantForm.NormalizedAt,InvariantForm.scale_form_apply,
      smul_eq_mul,inv_mul_cancel₀ an]
  let p := D.form.compl₁₂ (W.grading 1).subtype (W.grading 1).subtype
  have ex : ∃ f, Charged h 0 f ∧ p e f ≠ 0 := by
    by_contra! all
    obtain ⟨y,hy,ny⟩ := exists_grading_one_pair rad e.property (fun z => ne (Subtype.ext z))
    have le : Submodule.span ℂ {x | Charged h 0 x} ≤ LinearMap.ker (p e) :=
      Submodule.span_le.mpr (fun x hx => all x hx)
    have z : D.form e y = 0 := le (show (⟨y,hy⟩ : W.grading 1) ∈
      Submodule.span ℂ {x | Charged h 0 x} by rw [sp];trivial)
    rw [InvariantForm.scale_form_apply,smul_eq_mul] at z
    exact mul_ne_zero (inv_ne_zero an) ny z
  obtain ⟨f,⟨⟨b,hb⟩,_⟩,nf⟩ := ex
  have law := InvariantForm.eval_oneMode_grading1 (full.scale a⁻¹) normal e.property f.property
  have n : W.smul e 1 f ≠ 0 := by
    rw [law]
    exact smul_ne_zero (neg_ne_zero.mpr nf) nz
  have t : W.smul (⁅h,e⁆ : W.grading 1) 1 f + W.smul e 1 (⁅h,f⁆ : W.grading 1) = 0 :=
    (zeroMode_one_leibniz (W := W) h 1 e f).symm.trans (by
      rw [law,map_smul,zeroMode_one_vacuum,smul_zero])
  rw [he,hb] at t
  change W.smul ((2:ℂ) • e.val) 1 f + W.smul e 1 (b • f.val) = 0 at t
  rw [W.smul_smul_left,W.smul_smul_right,← add_smul] at t
  rw [eq_neg_of_add_eq_zero_left (show b+2=0 by
    rw [add_comm];exact (smul_eq_zero.mp t).resolve_right n)] at hb
  exact ⟨f,hb,n⟩

theorem root (D : Core h 0 R) (quiet : R.grading 1 = ⊥)
    (dual : W.SelfDual) (hh : W.smul h 1 h ≠ 0)
    (sp : Submodule.span ℂ {x | Charged h 0 x} = ⊤)
    (e : W.grading 1) (ne : e ≠ 0) (he : ⁅h,e⁆ = (2:ℂ) • e) :
    ∃ r : Roots W, r.h = h.val ∧ r.k = (0 : W.grading 1).val := by
  obtain ⟨f,hf,nz⟩ := partner dual sp e ne he
  have fh : ⁅f,h⁆ = (2:ℂ) • f := by rw [← lie_skew,hf,neg_smul,neg_neg]
  obtain ⟨a,eq⟩ := line D quiet hh ⁅f,e⁆ (by
    rw [leibniz_lie,hf,he,smul_lie,lie_smul,neg_smul,neg_add_cancel])
  have nonzero : a ≠ 0 := by
    intro z
    obtain ⟨t,ht⟩ : ∃ t : ℂ, t • W.vacuum = W.smul e 1 h := by
      have s : W.smul e 1 h ∈ W.grading 0 := W.smul_mem_grading e.property h.property 1
      rwa [W.vacuum_grade,Submodule.mem_span_singleton] at s
    have u : W.smul (⁅f,e⁆ : W.grading 1) 1 h + W.smul e 1 (⁅f,h⁆ : W.grading 1) = 0 :=
      (zeroMode_one_leibniz (W := W) f 1 e h).symm.trans
        (by rw [← ht,map_smul,zeroMode_one_vacuum,smul_zero])
    rw [eq,z,zero_smul,fh] at u
    change W.smul 0 1 h + W.smul e 1 ((2:ℂ) • f.val) = 0 at u
    rw [W.smul_zero_left,zero_add,W.smul_smul_right] at u
    exact smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) nz u
  let b := a⁻¹ • f
  have hb : ⁅h,b⁆ = (-2:ℂ) • b := by unfold b;rw [lie_smul,hf,smul_comm]
  have eh : ⁅e,h⁆ = (-2:ℂ) • e := by rw [← lie_skew,he,neg_smul]
  have bh : ⁅b,h⁆ = (2:ℂ) • b := by rw [← lie_skew,hb,neg_smul,neg_neg]
  have be : ⁅b,e⁆ = h := by unfold b;rw [smul_lie,eq,inv_smul_smul₀ nonzero]
  have fixed (v : W.grading 1) : W.zeroMode v 1 W.conformalVector = 0 := by
    rw [← Screening.screening_eq_zeroMode]
    exact Screening.screening_conformalVector W v.property
  exact ⟨⟨h,0,e,b,root_locally_nil W h e 2 (by norm_num) (congrArg Subtype.val he),
    root_locally_nil W h b (-2) (by norm_num) (congrArg Subtype.val hb),
    fixed e,fixed b,congrArg Subtype.val eh,congrArg Subtype.val bh,congrArg Subtype.val be,
    congrArg Subtype.val (lie_self e),congrArg Subtype.val (lie_self b),map_zero _,map_zero _⟩,
    rfl,rfl⟩

#print axioms root
end MonsterRoute.Reflection.Single
end
