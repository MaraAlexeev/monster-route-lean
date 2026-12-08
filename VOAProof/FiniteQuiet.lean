import CurrentSpectrum
import VOA.Classification.COne.DongMasonCOne
import VOA.Modules.ZhuVermaAnArchVhatJac3
import VOA.Examples.AffineSl2QuasiLisse
import VOA.Modules.PoissonDescent

/-! Finite automorphisms force the weight-one space of a strongly rational
VOA to vanish. No central charge, holomorphicity or classification is needed.
If a normalized current survived, its first and minus-first modes would
descend to a Weyl pair on the finite nonzero C₂ quotient. Take traces. -/
namespace MonsterRoute
open VOA Module

private theorem no_weyl_pair {A : Type} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] [Nontrivial A] (d m : End ℂ A)
    (eq : d*m = m*d + 1) : False := by
  have t := congrArg (LinearMap.trace ℂ A) eq
  rw [map_add,LinearMap.trace_mul_comm,LinearMap.trace_one] at t
  have z : (finrank ℂ A : ℂ) = 0 := (add_left_cancel (a := LinearMap.trace ℂ A (m*d))
    ((add_zero _).trans t)).symm
  exact (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := A)).ne') z

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem current_pair_contradiction (cof : C2Cofinite V) (vac : V.vacuum ≠ 0)
    (h b : A) (norm : V.smul h 1 b = V.vacuum) (zero : ∀ x, V.smul h 0 x = 0) : False := by
  have : FiniteDimensional ℂ (A₂ V) := cof
  have : Nontrivial (A₂ V) := QuasiLisseSl2.A₂_nontrivial V vac
  let d := mode (V.Y h) 1
  let m := mode (V.Y b) (-1)
  have deriv (u v : A) (n : ℤ) : d (V.smul u n v) = V.smul u n (d v) + V.smul (d u) n v := by
    have t := VHat.mode_commutator_vec V h u v 1 n
    have vanish (j : ℤ) (ne : j ≠ 1) :
        cbz 1 j • V.smul (V.smul h j u) (1+n-j) v = 0 := by
      by_cases z : j = 0
      · rw [z,zero,PreVertexAlgebra.smul_zero_left,smul_zero]
      suffices cbz 1 j = 0 by rw [this,zero_smul]
      rcases lt_or_ge j 0 with neg | pos
      · exact cbz_apply_neg _ neg
      rw [cbz_apply_nonneg _ pos,gBinom,Finset.prod_eq_zero (i := 1)
        (Finset.mem_range.mpr (by omega)) (by simp),zero_div]
    rw [finsum_eq_single _ 1 vanish,show cbz 1 1 = 1 by
      rw [cbz_apply_nonneg _ (by decide)]; norm_num [gBinom],
      one_smul,show 1+n-1 = n by omega] at t
    exact (sub_eq_iff_eq_add.mp t).trans (add_comm _ _)
  have stable : O₂ V ≤ Submodule.comap d (O₂ V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,rfl⟩
    change d (V.smul u (-2) v) ∈ O₂ V
    rw [deriv]
    exact (O₂ V).add_mem (Submodule.subset_span ⟨u,d v,rfl⟩)
      (Submodule.subset_span ⟨d u,v,rfl⟩)
  have mult : O₂ V ≤ Submodule.comap m (O₂ V) :=
    fun _ hx => poissonMul_mem_O₂_right V b hx
  apply no_weyl_pair ((O₂ V).mapQ (O₂ V) d stable) ((O₂ V).mapQ (O₂ V) m mult)
  apply LinearMap.ext
  intro q
  obtain ⟨x,rfl⟩ := (O₂ V).mkQ_surjective q
  change mk₂ V (d (V.smul b (-1) x)) = mk₂ V (V.smul b (-1) (d x)) + mk₂ V x
  rw [deriv,show d b = V.vacuum from norm,PreVertexAlgebra.smul_vacuum_left,ite_eq_left rfl,map_add]

theorem current_trace_contradiction (cof : C2Cofinite V) (vac : V.vacuum ≠ 0)
    (h : A) (norm : V.smul h 1 h = V.vacuum) (zero : ∀ x, V.smul h 0 x = 0) : False :=
  current_pair_contradiction V cof vac h h norm zero

theorem finite_quiet_strong (sr : StronglyRational V) (fin : Finite (Aut V)) :
    V.grading 1 = ⊥ := by
  by_contra ne
  have := V.finrank 1
  have := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨h,mem,norm⟩ := Classification.COne.DMCOne.exists_heisVector sr
    (finrank_pos (R := ℂ) (M := V.grading 1)).ne'
  exact current_trace_contradiction V sr.c2Cofinite sr.toStronglyFinite.vacuum_ne_zero h norm
    (Spectrum.zero V ⟨h,mem⟩ fin)

#print axioms finite_quiet_strong
end MonsterRoute
