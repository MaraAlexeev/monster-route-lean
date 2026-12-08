import ShellMoments

/-! Every nonminimal nonzero vector can be shortened by subtracting
a shortest vector. In particular the shell generates the lattice. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open MvPolynomial
variable {L : Lat} (S : System L)
local notation "dot" => B (L := L)
local notation "sq" => Q (L := L)

include S in
theorem System.reduce (y : L.carrier) (big : 4 < L.form y y) :
    ∃ x, L.form x x = 4 ∧ L.form (y-x) (y-x) < L.form y y := by
  by_contra! h
  have bound (i) : -2 ≤ L.form (S.v i) y ∧ L.form (S.v i) y ≤ 2 := by
    have a := h _ (S.norm i)
    have b := h (-(S.v i)) (by simp [S.norm])
    simp only [map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply,S.norm,
      L.isSymm.eq y (S.v i)] at a b
    omega
  have t := S.interpolate_poly (let z := S.lin (L.form y)
                               C 4 * z^5 + C (-5) * S.quad * z^3 + S.quad^2 * z) (by
    have f := S.lin_h (L.form y)
    exact (((isHomogeneous_C E (4:ℚ)).mul (f.pow 5)).add
      (((isHomogeneous_C E (-5:ℚ)).mul S.quad_h).mul (f.pow 3))).add ((S.quad_h.pow 2).mul f))
  have e := congrArg (eval (S.coords y)) t
  simp only [map_sum,map_mul,map_add,map_pow,eval_C,S.quad_eval,S.lin_eval,Q,B,S.norm] at e
  have zero (i : S.I) :
      (4:ℚ)*(L.form y (S.v i):ℚ)^5 + (-5)*(↑(4:ℤ):ℚ)*(L.form y (S.v i):ℚ)^3 +
        (↑(4:ℤ):ℚ)^2*(L.form y (S.v i):ℚ) = 0 := by
    rw [L.isSymm.eq y (S.v i)]
    obtain ⟨a,b⟩ := bound i
    generalize L.form (S.v i) y = n at *
    interval_cases n <;> norm_num
  simp only [zero,zero_mul,Finset.sum_const_zero] at e
  have p : (4:ℚ) < L.form y y := by exact_mod_cast big
  have nz : (L.form y y:ℚ)^3 * ((L.form y y:ℚ)-1) * (4*(L.form y y:ℚ)-1) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (pow_pos (by linarith) _) (by linarith)) (by linarith))
  apply nz
  linear_combination -e/2880

include S in
theorem generated : AddSubgroup.closure {x : L.carrier | L.form x x = 4} = ⊤ := by
  classical
  let G := AddSubgroup.closure {x : L.carrier | L.form x x = 4}
  by_contra h
  have ex : ∃ x, x ∉ G := by
    by_contra! t
    exact h (eq_top_iff.mpr (fun x _ => t x))
  let P (n : ℤ) := ∃ x, x ∉ G ∧ L.form x x = n
  obtain ⟨x,hx⟩ := ex
  obtain ⟨n,⟨y,hy,rfl⟩,low⟩ := Int.exists_least_of_bdd (P := P) (by
    refine ⟨4,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact S.geo.2.2.2.1 z (fun e => hz (e.symm ▸ G.zero_mem))) ⟨_,x,hx,rfl⟩
  have le := S.geo.2.2.2.1 y (fun e => hy (e.symm ▸ G.zero_mem))
  have big := lt_of_le_of_ne le (fun e => hy (AddSubgroup.subset_closure e.symm))
  obtain ⟨z,m,t⟩ := S.reduce y big
  apply (not_le.mpr t)
  refine low _ ⟨y-z,fun k => hy ?_,rfl⟩
  simpa using G.add_mem k (show z ∈ G from AddSubgroup.subset_closure m)

#print axioms generated
end MonsterRoute.Canonical.Kissing
