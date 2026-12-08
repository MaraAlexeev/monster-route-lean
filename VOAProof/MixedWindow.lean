import MixedNeutral
import NeutralWindow

/-! A bounded comparison after the single stress relation. The cutoff
bounds the grade of the old fixed state being tested. The circles used
in its expression can have higher inputs. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic.LineAndColumn
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {g h : Aut leechVOA} {n : ℕ} [NeZero n]
    {D : Gluing.Fields (ZMod (2*n)) A} {C : Gluing.Conformal D}
    (B : LineAndColumn g h n C M) {Y : Obj} {e : ExtendsFixed g Y.V}

theorem return_window (stress : C.ω ∈ ZhuTest.returns C)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h)
    (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    ∃ b : ℕ, (∀ d : ℤ, b ≤ d → C.grading d ≤ ZhuTest.rawC2 D) ∧
      ((∀ d : ℤ, 0 < d → d < b → ∀ u ∈ (fixedTheory (g*h)).grading d,
        B.j u ∈ ZhuTest.returns C) → point Y = moonPoint) := by
  have pn := NeZero.pos (2*n)
  obtain ⟨s⟩ := Gluing.normalize_cycle pn D.P B.iso
  let I := B.base s (primitive pn)
  have simple : (C.build s).IsSimple := ZhuTest.simple_of_stress B.vac_live
    (ZhuTest.rawO_le C s (ZhuTest.returns_le C stress))
  obtain ⟨b,hb,_⟩ := ZhuTest.raw_window C s (B.raw_finite hy cy quiet odd comm oh neg s simple)
  refine ⟨b,hb,fun low => B.compare_returns ?_ hy cy quiet odd comm oh neg⟩
  have all : ZhuTest.ReturnsTest C := by
    apply ZhuTest.neutral_cut C s b hb
    intro d p l x m e
    obtain ⟨u,rfl⟩ := (B.neutral _).mp e
    apply low d p l
    rw [VOA.Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
    apply I.j.inj
    rw [I.j.hom.map_L I.j.conformal,map_smul]
    exact (C.build s).L_zero_grading _ m
  exact fun d p u m => all d p _ (I.j.grade _ m) (B.at_zero u)

#print axioms return_window
end MonsterRoute.Canonical.Quartic.LineAndColumn
