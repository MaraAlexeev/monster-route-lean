import RawRegularity
import ActivePhases

/-! Only opposite-block products enter the neutral Zhu test. The
projective scalars do not enter. In a sector realization these
products return to the original fixed algebra. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module Fractional.Column
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {N : ℕ} [NeZero N]
    {D : Gluing.Fields (ZMod N) A} (C : Gluing.Conformal D)

def returns : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ i u v, ∃ p : ℕ, D.proj i u = u ∧ D.proj (-i) v = v ∧ u ∈ C.grading p ∧
    x = ∑ k ∈ Finset.range (p+1), cbz (p:ℤ) (k:ℤ) • mode (D.Y u) ((k:ℤ)-2) v}

theorem returns_le : returns C ≤ rawO C := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,u,v,p,h,t,m,rfl⟩
  exact Submodule.subset_span ⟨i,-i,u,v,p,h,t,m,rfl⟩

theorem projected : rawO C ≤ (returns C).comap (D.proj 0) := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,j,u,v,p,h,t,m,e⟩
  have q : D.proj (i+j) x = x := by
    rw [e,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,mode,D.shifts i j _ _ h t]
  change D.proj 0 x ∈ returns C
  by_cases z : i+j = 0
  · rw [z] at q
    rw [q]
    have b : j = -i := by rw [eq_neg_iff_add_eq_zero,add_comm,z]
    subst j
    exact Submodule.subset_span ⟨i,u,v,p,h,t,m,e⟩
  rw [← q,D.off _ _ (Ne.symm z)]
  exact Submodule.zero_mem _

def ReturnsTest : Prop :=
  ∀ d : ℤ, 0 < d → ∀ x ∈ C.grading d, D.proj 0 x = x → x ∈ returns C

theorem test_of_vanish (van : ∀ d : ℤ, 0 < d → C.grading d ≤ rawO C) : ReturnsTest C := by
  intro d p x m e
  rw [← e]
  exact projected C (van d p m)

theorem test_neutral (test : ReturnsTest C) (s : D.P.Solution) :
    Neutral (C.build s) (normalizedLine C s).toBlocks :=
  ⟨C.project,(normalizedLine C s).stress,(normalizedLine C s).product,
    fun d p x m e => rawO_le C s (returns_le C (test d p x m e))⟩

#print axioms projected
#print axioms test_neutral
end MonsterRoute.Canonical.ZhuTest
