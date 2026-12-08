import LineTurn
import FiniteZhu
import VOA.Core.QuotientVOA
import Membership

/-! Two span tests on the unnormalized line imply regularity and
holomorphicity of its normalized products. In particular simplicity
does not have to be supplied. The lowest grade of a proper ideal
would contradict the vanishing of positive Zhu classes. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum Fractional.Column
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

theorem simple_of_stress (vac : V.vacuum ≠ 0) (stress : V.conformalVector ∈ O V) : V.IsSimple := by
  classical
  refine ⟨fun e => vac (e.le (show V.vacuum ∈ (⊤ : Submodule ℂ A) from trivial)),fun I ideal => ?_⟩
  by_cases top : I = ⊤
  · exact Or.inr top
  left
  have no : V.vacuum ∉ I := fun m => top (InvariantForm.ideal_eq_top_of_vacuum_mem ideal m)
  have zero (d : ℤ) (x : A) (hx : x ∈ I) (m : x ∈ V.grading d) (le : d ≤ 0) : x = 0 := by
    rcases lt_or_eq_of_le le with neg|rfl
    · rwa [V.positivity _ neg,Submodule.mem_bot] at m
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
    by_cases nz : c = 0
    · rw [nz,zero_smul]
    exact (no (by simpa only [inv_smul_smul₀ nz] using I.smul_mem c⁻¹ hx)).elim
  have all : ∀ b : ℕ, ∀ d : ℤ, d < b → ∀ x ∈ I, x ∈ V.grading d → x = 0 := by
    intro b
    induction b with
    | zero => intro d lt x hx m; exact zero d x hx m (by omega)
    | succ b ih =>
      intro d lt x hx m
      rcases le_or_gt d 0 with le|pos
      · exact zero d x hx m le
      have low : x ∈ Omega (adjointWeakModule V) := by
        intro k u hu i le
        exact ih _ (by omega) _ (ideal u x i hx) (V.smul_mem_grading hu m i)
      have eq : V.smul V.conformalVector 1 x = 0 := energy_of_stress _ stress low
      have t : V.smul V.conformalVector 1 x = (d:ℂ) • x := V.L_zero_grading _ m
      exact (smul_eq_zero.mp (t.symm.trans eq)).resolve_left (Int.cast_ne_zero.mpr pos.ne')
  have gr : I = ⨆ d : ℤ, I ⊓ V.grading d := QuotVOA.isGradedIdeal_of_isIdeal ideal
  exact bot_unique (gr.le.trans (iSup_le (fun d x hx => all (d.toNat+1) d (by omega) x hx.1 hx.2)))

theorem simple_of_vanish (vac : V.vacuum ≠ 0) (van : Vanishes V) : V.IsSimple :=
  simple_of_stress vac (van 2 (by decide) V.conformal_mem)

variable {N : ℕ} [NeZero N] {D : Gluing.Fields (ZMod N) A} (C : Gluing.Conformal D)

def rawC2 (D : Gluing.Fields (ZMod N) A) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ i j u v, D.proj i u = u ∧ D.proj j v = v ∧
    x = mode (D.Y u) (-2) v}

def rawO : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ i j u v, ∃ p : ℕ, D.proj i u = u ∧ D.proj j v = v ∧ u ∈ C.grading p ∧
    x = ∑ k ∈ Finset.range (p+1), cbz (p:ℤ) (k:ℤ) • mode (D.Y u) ((k:ℤ)-2) v}

theorem rawC2_le (S : D.P.Solution) : rawC2 D ≤ O₂ (C.build S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,u,v,hu,hv,rfl⟩
  obtain ⟨a,nz,e⟩ := (C.extends_build S).2.2.2.2.2 i j
  have m : (C.build S).smul u (-2) v ∈ O₂ (C.build S) := Submodule.subset_span ⟨u,v,rfl⟩
  rw [e _ _ hu hv] at m
  have q := Submodule.smul_mem _ a⁻¹ m
  rw [inv_smul_smul₀ nz] at q
  exact q

theorem rawO_le (S : D.P.Solution) : rawO C ≤ O (C.build S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,u,v,p,hu,hv,m,rfl⟩
  obtain ⟨a,nz,e⟩ := (C.extends_build S).2.2.2.2.2 i j
  have t := residue_base_mem_O (C.build S) (show u ∈ (C.build S).grading p from m) v
  simp_rw [e _ _ hu hv,smul_comm _ a] at t
  rw [← Finset.smul_sum] at t
  have q := Submodule.smul_mem _ a⁻¹ t
  rw [inv_smul_smul₀ nz] at q
  exact q

/-- Two ordinary linear spans suffice before the scalar normalization. -/
def RawTest : Prop :=
  FiniteDimensional ℂ (A ⧸ rawC2 D) ∧ ∀ d : ℤ, 0 < d → C.grading d ≤ rawO C

theorem raw_regular (test : RawTest C) (vac : C.vac ≠ 0)
    (primary : ∀ x ∈ C.grading 1, mode (D.Y C.ω) 2 x = 0)
    (S : D.P.Solution) : StronglyRational (C.build S) ∧ Holomorphic (C.build S) := by
  have van : Vanishes (C.build S) := fun d pos => (test.2 d pos).trans (rawO_le C S)
  have simple := simple_of_vanish vac van
  obtain ⟨rat,hol⟩ := both simple van
  refine ⟨⟨⟨simple,(VertexOperatorAlgebra.selfDual_iff simple).mpr ?_,?_⟩,rat⟩,hol⟩
  · intro x hx
    change mode (D.corrected S C.ω) (1+1) x = 0
    rw [D.neutral S _ C.stress_zero]
    exact primary x hx
  · let := test.1
    exact FiniteDimensional.of_surjective (Submodule.factor (rawC2_le C S))
      (Submodule.factor_surjective (rawC2_le C S))

#print axioms simple_of_vanish
#print axioms raw_regular
end MonsterRoute.Canonical.ZhuTest
