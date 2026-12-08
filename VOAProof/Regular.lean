import ShiftAut

/-! The diagonal shift uses a genuinely regular E8 vector. -/
namespace MonsterRoute.Alcove
open VOA.CartanLattices

theorem basis_sum (x : E) : ∑ i, x i • simple i = x := by
  funext j
  simp [Finset.sum_apply,simple]

theorem height (x : E) : B rho x = ∑ i, x i := by
  conv_lhs => rhs; rw [← basis_sum x]
  simp only [map_sum,map_smul,smul_eq_mul,fun i => (data_simple i).2,mul_one]

theorem norm_two_le {x : E} (h : x ≠ 0) : 2 ≤ B x x := by
  have p : 0 < B x x := e8_posDef x h
  have e : 2 ∣ B x x := e8_even x
  omega

theorem mixed (x : E) : B (fun i => max (x i) 0) (fun i => max (-x i) 0) ≤ 0 := by
  have off : ∀ i j : Fin 8, i ≠ j → CartanMatrix.E 8 i j ≤ 0 := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | decide
  rw [evalB]
  apply Finset.sum_nonpos
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_nonpos
  intro j _
  by_cases e : i = j
  · subst j
    by_cases p : 0 ≤ x i
    · rw [max_eq_right (neg_nonpos.mpr p)]; simp
    · rw [max_eq_right (le_of_not_ge p)]; simp
  · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (mul_nonpos_of_nonpos_of_nonneg (off i j e) (le_max_right _ _))

theorem nonzero_height {x : E} (h : B x x = 2) : B rho x ≠ 0 := by
  let p : E := fun i => max (x i) 0
  let q : E := fun i => max (-x i) 0
  have eq : x = p - q := by funext i; simp [p,q]
  have t : B p q ≤ 0 := mixed x
  have pn : ∀ i, 0 ≤ p i := fun _ => le_max_right _ _
  have qn : ∀ i, 0 ≤ q i := fun _ => le_max_right _ _
  have zero (v : E) (n : ∀ i, 0 ≤ v i) (z : B rho v = 0) : v = 0 := by
    rw [height] at z
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => n j)).mp z i (Finset.mem_univ i)
    exact this
  rw [eq] at h ⊢
  intro z
  rw [map_sub] at z
  have np : p ≠ 0 := by
    intro e
    rw [e,map_zero] at z
    rw [e,zero q qn (by omega)] at h
    simp at h
  have nq : q ≠ 0 := by
    intro e
    rw [e,map_zero] at z
    exact np (zero p pn (by omega))
  simp only [map_sub,LinearMap.sub_apply,sym q p] at h
  linarith [norm_two_le np,norm_two_le nq]

theorem dominant_high {x : E} (h : B x x = 2)
    (p : ∀ i, 0 ≤ B x (simple i)) : x = high := by
  have nz : ∃ i, B x (simple i) ≠ 0 := by
    by_contra! z
    have t : B x x = 0 := by
      conv_lhs => rhs; rw [← basis_sum x]
      simp only [map_sum,map_smul,z,smul_zero,Finset.sum_const_zero]
    omega
  have ge : 2 ≤ B x high := by
    rw [marks]
    obtain ⟨i,hi⟩ := nz
    have := p 0; have := p 1; have := p 2; have := p 3
    have := p 4; have := p 5; have := p 6; have := p 7
    fin_cases i <;> simp at hi <;> omega
  by_contra ne
  have t := norm_two_le (sub_ne_zero.mpr ne)
  simp only [map_sub,LinearMap.sub_apply,sym high x,h,data_high.1] at t
  omega

theorem upper {x : E} (h : B x x = 2) : B rho x ≤ 29 := by
  classical
  let f (y : E) := B (rho-y) (rho-y)
  have form (y : E) (hy : B y y = 2) : f y = 622 - 2*B rho y := by
    simp only [f,map_sub,LinearMap.sub_apply,sym y rho,rho_norm,hy]
    ring
  have p : ∃ k : ℕ, ∃ y, B y y = 2 ∧ (f y).toNat = k := ⟨_,x,h,rfl⟩
  obtain ⟨y,hy,fy⟩ := Nat.find_spec p
  have best (z : E) (hz : B z z = 2) : B rho z ≤ B rho y := by
    have t := Nat.find_min' p (show ∃ v, B v v = 2 ∧ (f v).toNat = (f z).toNat from ⟨z,hz,rfl⟩)
    have nn : 0 ≤ f z := nonneg_E8 _
    have := form z hz
    have := form y hy
    omega
  have dom (i : Fin 8) : 0 ≤ B y (simple i) := by
    have t := best (y - B y (simple i) • simple i)
      (by rw [expand _ _ _ (data_simple i).1,hy]; ring)
    rw [map_sub,map_smul,smul_eq_mul,(data_simple i).2] at t
    omega
  have := best x h
  rwa [dominant_high hy dom,data_high.2] at this

theorem regular_rho : Regular 30 rho := by
  intro x h hd
  have a := upper h
  have b := upper (x := -x) (by simp [h])
  rw [map_neg] at b
  have := nonzero_height h
  omega

#print axioms regular_rho
end MonsterRoute.Alcove
