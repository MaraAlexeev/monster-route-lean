import ReturnCircles
import LineIndependence
import FiniteZhu

/-! A bound on the input grades in the neutral circle test. Projection
to charge zero commutes with weight, and sends any circle to a linear
combination of circles with opposite charges. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module Fractional.Column
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {N : ℕ} [NeZero N]
    {D : Gluing.Fields (ZMod N) A} (C : Gluing.Conformal D)

def Below (b : ℕ) : Prop :=
  ∀ d : ℤ, 0 < d → d < b → ∀ x ∈ C.grading d, D.proj 0 x = x → x ∈ returns C

theorem neutral_cut (s : D.P.Solution) (b : ℕ)
    (cut : ∀ d : ℤ, b ≤ d → C.grading d ≤ rawC2 D) (low : Below C b) : ReturnsTest C := by
  let V := C.build s
  let K := (returns C).comap (D.proj 0)
  have subset : O V ≤ K := by
    rw [← rawO_eq C s]
    exact projected C
  suffices ∀ t : ℕ, ∀ d : ℤ, 0 < d → d < t → V.grading d ≤ K by
    intro d p x m e
    rw [← e]
    exact this (d.toNat+1) d p (by omega) m
  intro t
  induction t with
  | zero => intro d p l; omega
  | succ t ih =>
    intro d p l x m
    rcases lt_or_ge d b with small|big
    · exact low d p small _ (C.project 0 d x m) (D.idem 0 x)
    have z := cut d big m
    rw [rawC2_eq C s] at z
    have g := O₂_inf_grading_le_span_deg V d
      (show x ∈ O₂ V ⊓ V.grading d from ⟨z,m⟩)
    refine Submodule.span_le.mpr ?_ g
    rintro _ ⟨a,q,u,v,hu,hv,e,rfl⟩
    rcases lt_or_ge a 0 with neg|na
    · rw [V.positivity _ neg,Submodule.mem_bot] at hu
      rw [hu,PreVertexAlgebra.smul_zero_left]
      exact K.zero_mem
    rcases lt_or_ge q 0 with neg|nq
    · rw [V.positivity _ neg,Submodule.mem_bot] at hv
      rw [hv,PreVertexAlgebra.smul_zero_right]
      exact K.zero_mem
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, a = (r:ℤ) := ⟨a.toNat,by omega⟩
    have h := subset (residue_base_mem_O V hu v)
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.cast_zero,cbz_zero,one_smul,zero_sub] at h
    have tail : (∑ j ∈ Finset.range r, cbz (r:ℤ) ((j+1:ℕ):ℤ) •
        V.smul u (((j+1:ℕ):ℤ)-2) v) ∈ K := by
      refine K.sum_mem fun j hj => K.smul_mem _ ?_
      have := Finset.mem_range.mp hj
      exact ih _ (by omega) (by omega) (V.smul_mem_grading hu hv (((j+1:ℕ):ℤ)-2))
    change V.smul u (-2) v ∈ K
    simpa only [add_sub_cancel_left] using K.sub_mem h tail

#print axioms neutral_cut
end MonsterRoute.Canonical.ZhuTest
