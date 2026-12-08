import ShiftFormula

/-! The Weyl current and the conformal vector need only the first
two correction coefficients. Their shifts account respectively for
the linear and quadratic terms in the new energy. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open HeisenbergN MvPolynomial VOA.VertexOperatorAlgebra

theorem current_grade : H ∈ bigradα triple (1,0) := by
  rw [H,hSt_eq_sum]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  refine ⟨X ((0:ℕ),a),?_,?_⟩
  · change _ ∈ gradingZN (triple.rank) 1
    rw [gradingZN_of_nonneg (by norm_num)]
    exact isWeightedHomogeneous_X ℂ weightFnN ((0:ℕ),a)
  · rw [mkEα_apply,wordStateLatGen_eq,wordStateN_cons,wordStateN_nil,mul_one]

theorem omega_grade : ((V).conformalVector) ∈ bigradα triple (2,0) :=
  Submodule.mem_map_of_mem (ωN_mem_gradingZN_two (triple.rank) 1)

theorem hh : mode ((V).Y H) 1 H = (1860:ℂ) • ((V).vacuum) := by
  have t := lattice_current_pair triple (copies_even e8_even 3) (copies_pos e8_posDef 3)
    diagonal diagonal 1 (by decide)
  rw [ite_eq_left rfl,diagonal_norm] at t
  norm_num at t
  exact t

private theorem above (n : ℤ) (hi : 1 < n) : (V).smul ((V).conformalVector) n H = 0 := by
  have h : H ∈ (V).grading 1 := AffineGeneral.LatticeLie.hSt_mem_gradingLatGen triple diagonal
  by_cases e : n = 2
  · subst n
    exact (start_strongFinite 3).L_one_grading_one_eq_zero h
  have m := (V).smul_mem_grading (V).conformal_mem h n
  rwa [(V).positivity _ (by omega),Submodule.mem_bot] at m

theorem hw_one : mode ((V).Y H) 1 ((V).conformalVector) = H := by
  change (V).smul H 1 ((V).conformalVector) = _
  rw [(V).skew_mode,finsum_eq_single _ 0]
  · have h : H ∈ (V).grading 1 := AffineGeneral.LatticeLie.hSt_mem_gradingLatGen triple diagonal
    have e : (V).smul ((V).conformalVector) 1 H = H := by
      have t := (V).L_zero_grading H h
      rw [Int.cast_one,one_smul] at t
      exact t
    rw [Y_apply_eq_smul,show -(-(1:ℤ)-1-(↑(0:ℕ):ℤ))-1 = 1 by norm_num,e]
    norm_num [VOA.sgn]
  intro l ne
  rw [Y_apply_eq_smul,above _ (by omega),map_zero,smul_zero,smul_zero]

theorem hw_two : mode ((V).Y H) 2 ((V).conformalVector) = 0 := by
  change (V).smul H 2 ((V).conformalVector) = _
  rw [(V).skew_mode]
  exact finsum_eq_zero_of_forall_eq_zero fun l => by
    rw [Y_apply_eq_smul,above _ (by omega),map_zero,smul_zero,smul_zero]

theorem first (j : ℕ) (x : FockSpace) :
    coeff j 1 x = ((j:ℂ)/30) • mode ((V).Y H) 1 x := by
  rw [coeff]
  norm_num [Fin.sum_univ_one,coeff]

theorem second (j : ℕ) :
    coeff j 2 ((V).conformalVector) = (31 * (j:ℂ)^2 / 30) • ((V).vacuum) := by
  rw [coeff,LinearMap.smul_apply,Fin.sum_univ_two,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  simp only [Fin.val_zero,Fin.val_one,first,hw_one,show coeff j 0 = 1 by rw [coeff],End.one_apply]
  norm_num [hw_two,hh,smul_smul]
  ring_nf
  change _ • mode ((V).Y H) 2 (V).conformalVector +
    _ • mode ((V).Y H) 1 H = _
  rw [hw_two,hh,smul_zero,zero_add,smul_smul]
  congr 1
  ring

theorem current (j : ℕ) (x : FockSpace) :
    fields j H 0 x = (V).smul H 0 x + (62*(j:ℂ)) • x := by
  have t := at_mode j current_grade 0
  rw [show 30*0-offset j (1,0) = 0 by simp [offset]] at t
  rw [t]
  norm_num [Finset.sum_range_succ,first,hh,show coeff j 0 = 1 by rw [coeff],
    PreVertexAlgebra.smul_def,mode_smul,smul_smul]
  ring_nf
  change ((j:ℂ) * (1/30)) • (V).smul (mode ((V).Y H) 1 H) (-1) x = _
  rw [hh,PreVertexAlgebra.smul_smul_left,
    PreVertexAlgebra.smul_vacuum_left,ite_eq_left rfl,smul_smul]
  congr 1
  ring

theorem conformal (j : ℕ) (x : FockSpace) :
    fields j ((V).conformalVector) 30 x = (V).L 0 x + ((j:ℂ)/30) • (V).smul H 0 x +
      (31*(j:ℂ)^2/30) • x := by
  have t := at_mode j omega_grade 1
  rw [show 30*1-offset j (2,0) = 30 by simp [offset]] at t
  rw [t]
  norm_num [Finset.sum_range_succ,first,hw_one,second,show coeff j 0 = 1 by rw [coeff],
    PreVertexAlgebra.smul_def,mode_smul,VertexOperatorAlgebra.L_def]

  change (V).L 0 x + ((j:ℂ)/30) • (V).smul (mode ((V).Y H) 1 (V).conformalVector) 0 x +
    (31*(j:ℂ)^2/30) • (V).smul (V).vacuum (-1) x = _
  rw [hw_one,
    PreVertexAlgebra.smul_vacuum_left,ite_eq_left rfl]
  rfl

#print axioms current
#print axioms conformal
end MonsterRoute.Neighbour.Li
