import ParityQuotient

/-! A homogeneous odd vector eventually vanishes under translation in
the relative quotient. Project a coboundary_of_control one degree at a time. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

local notation "D" => V.toPreVertexAlgebra.T

theorem D_pow_rel {v} (hv : v ∈ rel g) (k : ℕ) : (D ^ k) v ∈ rel g := by
  induction k with
  | zero => simpa using hv
  | succ k ih => rw [pow_succ',End.mul_apply]; exact D_rel ih

theorem torsion_of_control (p : Control g) {v n} (grade : v ∈ V.grading n) (odd : g v = -v) :
    ∃ k : ℕ, (D ^ k) v ∈ rel g := by
  obtain ⟨w,h⟩ := coboundary_of_control p odd
  obtain ⟨N,cut⟩ := bounded V w
  have step (j) : piHom V j v + piHom V j w - D (piHom V (j-1) w) ∈ rel g := by
    have t := project_rel h j
    rwa [map_sub,map_add,project_D] at t
  have below (k : ℕ) : ∀ j : ℤ, j < n → j ≤ -(N:ℤ)-1+k → piHom V j w ∈ rel g := by
    induction k with
    | zero =>
      intro j _ le
      rw [cut j (by omega)]
      exact (rel g).zero_mem
    | succ k ih =>
      intro j lt le
      have t := step j
      rw [piHom_of_mem_ne V (by omega) grade,zero_add] at t
      simpa only [sub_add_cancel] using (rel g).add_mem t (D_rel (ih (j-1) (by omega) (by omega)))
  have above (k : ℕ) : (D ^ k) v + piHom V (n+k) w ∈ rel g := by
    induction k with
    | zero =>
      have t := step n
      rw [piHom_of_mem V grade] at t
      have b := below (n+N+2).toNat (n-1) (by omega) (by omega)
      simpa using (rel g).add_mem t (D_rel b)
    | succ k ih =>
      have t := step (n+(k+1:ℕ))
      rw [piHom_of_mem_ne V (by omega) grade,zero_add,
        show n + ((k+1:ℕ):ℤ) - 1 = n+k by omega] at t
      rw [pow_succ',End.mul_apply]
      have u := D_rel ih
      rw [map_add] at u
      convert (rel g).add_mem u t using 1
      abel
  let k := (N-n+1).toNat
  exact ⟨k,by simpa only [cut (n+k) (by dsimp [k]; omega),add_zero] using above k⟩

theorem uniform_of_control (p : Control g) (n : ℤ) :
    ∃ k : ℕ, ∀ v ∈ V.grading n, (D ^ k) (v - g v) ∈ rel g := by
  classical
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional (V.grading n)).mpr (V.finrank n)
  have bound (v : s) : ∃ k : ℕ, (D ^ k) (v.val - g v.val) ∈ rel g := by
    have m : v.val ∈ V.grading n := hs ▸ Submodule.subset_span v.property
    exact torsion_of_control p ((V.grading n).sub_mem m (g.map_grading m)) (by rw [map_sub,p.sq,neg_sub])
  choose k hk using bound
  let K := Finset.univ.sup k
  refine ⟨K,?_⟩
  rw [← hs]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    let x : s := ⟨v,h⟩
    have le : k x ≤ K := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel le,pow_add,End.mul_apply]
    exact D_pow_rel (hk x) _
  | zero => simp
  | add _ _ _ _ a b =>
    rw [map_add,add_sub_add_comm,map_add]
    exact (rel g).add_mem a b
  | smul c _ _ a => rw [map_smul,← smul_sub,map_smul]; exact (rel g).smul_mem c a

theorem torsion (p : Pair g) {v n} (grade : v ∈ V.grading n) (odd : g v = -v) :
    ∃ k : ℕ, (D ^ k) v ∈ rel g :=
  torsion_of_control p.controls grade odd

theorem uniform (p : Pair g) (n : ℤ) :
    ∃ k : ℕ, ∀ v ∈ V.grading n, (D ^ k) (v - g v) ∈ rel g :=
  uniform_of_control p.controls n

#print axioms uniform
end MonsterRoute.Parity
