import VOA.Moonshine.CyclicTwisted

/-! Lower a nonzero twisted Fock vector to a nonzero ground vector, even
when it is an inhomogeneous sum entangled with the finite charge space. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.Moonshine VOA.TwistedHeisenberg MvPolynomial
open scoped TensorProduct
abbrev Var := ℕ × Fin 24
abbrev Exp := Var →₀ ℕ

def coefficient (m : Exp) : Tw →ₗ[ℂ] leechT :=
  (TensorProduct.lid ℂ leechT).toLinearMap.comp
    (LinearMap.rTensor leechT
      ({ toFun := fun p : FockT 24 => p.coeff m
         map_add' := by simp
         map_smul' := by simp } : FockT 24 →ₗ[ℂ] ℂ))

theorem coefficient_pure (m : Exp) (p : FockT 24) (t : leechT) :
    coefficient m (p ⊗ₜ t) = p.coeff m • t := by
  rw [coefficient,LinearMap.comp_apply,LinearMap.rTensor_tmul]
  rfl

theorem expansion (x : Tw) : ∃ s : Finset Exp,
    (∀ m ∉ s, coefficient m x = 0) ∧
    ∀ u : Finset Exp, s ⊆ u → x = ∑ m ∈ u, monomial m (1:ℂ) ⊗ₜ coefficient m x := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅,by simp,by simp⟩
  | add x y hx hy =>
    obtain ⟨s,ns,es⟩ := hx
    obtain ⟨t,nt,et⟩ := hy
    refine ⟨s ∪ t,?_,?_⟩
    · intro m h
      simp only [Finset.mem_union,not_or] at h
      rw [map_add,ns m h.1,nt m h.2,add_zero]
    · intro u hu
      simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (es u (Finset.union_subset_iff.mp hu).1)
        (et u (Finset.union_subset_iff.mp hu).2)
  | tmul p t =>
    refine ⟨p.support,?_,?_⟩
    · intro m h
      rw [coefficient_pure,show p.coeff m = 0 from Classical.byContradiction (fun n => h (mem_support_iff.mpr n)),zero_smul]
    · intro u hu
      have e : p = ∑ m ∈ u, monomial m (p.coeff m) := by
        rw [← Finset.sum_subset hu (by
          intro i _ hi; rw [show p.coeff i = 0 from Classical.byContradiction (fun n => hi (mem_support_iff.mpr n)),map_zero])]
        exact p.as_sum
      conv_lhs => rw [e,TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [coefficient_pure,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
      congr 1
      ext j
      simp [coeff_monomial]

def lower (v : Var) := (modeT 24 v.2 (2 * (v.1:ℤ) + 1)).rTensor leechT

theorem coeff_lower (v : Var) (m : Exp) (x : Tw) :
    coefficient m (lower v x) =
      ((((2 * (v.1:ℤ) + 1 : ℤ) : ℂ) / 2) * ((m v : ℂ)+1)) •
        coefficient (m + Finsupp.single v 1) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,smul_add]
  | tmul p t =>
    rw [lower,LinearMap.rTensor_tmul,modeT_annihilation,coefficient_pure,
      coefficient_pure,coeff_smul,coeff_pderiv,smul_smul,smul_eq_mul]
    congr 1
    change _ * (p.coeff (m + Finsupp.single v 1) * ((m v:ℂ)+1)) = _
    ring

def bounded (x : Tw) (n : ℕ) := ∀ m : Exp, n < m.degree → coefficient m x = 0

theorem bound_exists (x : Tw) : ∃ n, bounded x n := by
  obtain ⟨s,h,_⟩ := expansion x
  refine ⟨s.sup (fun m => m.degree),fun m hm => h m (fun e => ?_)⟩
  exact (Finset.le_sup (f := fun m : Exp => m.degree) e).not_gt hm

theorem killed_ground (x : Tw) (h : ∀ v, lower v x = 0) :
    x = vacT 24 ⊗ₜ coefficient 0 x := by
  classical
  have kill (m : Exp) (ne : m ≠ 0) : coefficient m x = 0 := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp (show (fun i => m i) ≠ fun _ => 0 from
      fun e => ne (Finsupp.ext (congrFun e)))
    have le : Finsupp.single v 1 ≤ m := by
      intro i
      by_cases e : v = i
      · subst i; simp; omega
      · simp [e]
    let k := m - Finsupp.single v 1
    have t := coeff_lower v k x
    rw [h,map_zero,show k + Finsupp.single v 1 = m from tsub_add_cancel_of_le le] at t
    exact (smul_eq_zero.mp t.symm).resolve_left (by
      apply mul_ne_zero
      · apply div_ne_zero _ two_ne_zero
        exact_mod_cast (by omega : 2 * (v.1:ℤ) + 1 ≠ 0)
      · exact Nat.cast_add_one_ne_zero _)
  obtain ⟨s,_,e⟩ := expansion x
  rw [e (insert 0 s) (Finset.subset_insert _ _),Finset.sum_eq_single_of_mem 0
    (Finset.mem_insert_self _ _) (by intro m _ ne; rw [kill m ne,TensorProduct.tmul_zero])]
  simp [vacT,coefficient_pure]

theorem ground (U : Submodule ℂ Tw) (stable : ∀ v x, x ∈ U → lower v x ∈ U)
    (x : Tw) (hx : x ∈ U) (ne : x ≠ 0) : ∃ t : leechT, t ≠ 0 ∧ vacT 24 ⊗ₜ t ∈ U := by
  classical
  have ex : ∃ n, ∃ y ∈ U, y ≠ 0 ∧ bounded y n := by
    obtain ⟨n,h⟩ := bound_exists x
    exact ⟨n,x,hx,ne,h⟩
  obtain ⟨y,hy,ny,b⟩ := Nat.find_spec ex
  have kill (v : Var) : lower v y = 0 := by
    by_contra nz
    have drop (m : Exp) (hm : Nat.find ex ≤ m.degree) : coefficient m (lower v y) = 0 := by
      rw [coeff_lower,b _ (by rw [map_add,Finsupp.degree_single]; omega),smul_zero]
    by_cases z : Nat.find ex = 0
    · obtain ⟨s,_,e⟩ := expansion (lower v y)
      apply nz
      rw [e s le_rfl]
      exact Finset.sum_eq_zero (fun m _ => by rw [drop m (by omega),TensorProduct.tmul_zero])
    · exact (Nat.find_min ex (Nat.sub_lt (Nat.pos_of_ne_zero z) one_pos))
        ⟨_,stable v y hy,nz,fun m hm => drop m (by omega)⟩
  have e := killed_ground y kill
  exact ⟨_,fun h => ny (e.trans (by rw [h,TensorProduct.tmul_zero])),e ▸ hy⟩

#print axioms ground
end MonsterRoute.Twist
