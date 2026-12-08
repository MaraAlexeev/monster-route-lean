import SeedSimple
import MixedNeutral
import OldReturns

/-! Recognition directly on a reconstructed simple cycle. No
orbifold edge or projective fields are assumed. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}
    {D : Seeds.Cycle U t vac T (2*n)} {C : Seeds.Stress (insert t U) vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

structure Placement (g h : Aut leechVOA) (D : Seeds.Cycle U t vac T (2*n))
    (C : Seeds.Stress (insert t U) vac T) where
  stress : C.w ∈ U
  j : ExtendsFixed (g*h) (D.algebra C)
  neutral : ∀ x, D.p 0 x = x ↔ x ∈ LinearMap.range j.f
  first : ∃ x, D.p 1 x = x ∧ x ∈ C.grade 1 ∧ x ≠ 0
  original : Sample g n
  even : A →ₗ[ℂ] original.carrier
  action : ∀ u i x, even ((D.algebra C).smul (j.f u) i x) =
    original.twist.YM u.val ((n:ℤ)*i) (even x)
  live : ∃ x, D.p ((n+1:ℕ) : ZMod (2*n)) x = x ∧ even x ≠ 0

namespace Placement
variable (B : Placement g h D C)
abbrev root (n : ℕ) [NeZero n] := primitive (NeZero.pos (2*n))
abbrev z := (D.line C B.stress).turn (root n)

def copy : FixedCopy (fixedTheory (g*h)) B.z where
  j := B.j
  range := fun x => ((D.line C B.stress).fixed (root n) x).trans (B.neutral x)

theorem exact_order : orderOf B.z = 2*n := by
  obtain ⟨x,m,_,l⟩ := B.first
  exact (D.line C B.stress).exact_order (root n) (by have := NeZero.pos n;omega) ⟨x,m,l⟩

include B in
theorem loud : ¬ (pack (D.algebra C)).quiet := by
  obtain ⟨x,_,m,l⟩ := B.first
  exact fun h => l (h.le m)

include B in
theorem project_grade (i d x) (m : x ∈ C.grade d) : D.p i x ∈ C.grade d := by
  rw [C.weight,← D.projected_neutral C.w B.stress,(C.weight d x).mp m,map_smul]

include B in
theorem self (hh : (g*h)^n = h) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    (D.algebra C).SelfDual := by
  apply (VertexOperatorAlgebra.selfDual_iff (D.isSimple C B.stress)).mpr
  intro x hx
  have z : D.p 0 x = 0 := by
    obtain ⟨u,hu⟩ := (B.neutral _).mp (D.same 0 x)
    have m : u ∈ (fixedTheory (g*h)).grading 1 := by
      rw [VOA.Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
      apply B.j.inj
      rw [B.j.hom.map_L B.j.conformal,map_smul,hu]
      exact (D.algebra C).L_zero_grading _ (B.project_grade 0 1 x hx)
    have e := aut_fixed_power (show (g*h) u.val = u.val from u.property _ (Subgroup.mem_zpowers _)) n
    rw [hh,neg u.val m] at e
    rw [← hu,show u = 0 from Subtype.ext (neg_fixed_zero _ e),map_zero]
  have low : (D.algebra C).L 1 x ∈ (D.algebra C).grading 0 :=
    (D.algebra C).smul_mem_grading (D.algebra C).conformal_mem hx 2
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp ((D.algebra C).vacuum_grade.le low)
  have f := D.projected_neutral C.w B.stress 0 2 x
  have eq : (D.algebra C).L 1 x = mode C.w 2 x := by
    change mode (D.system.Y (C.w 0 vac)) 2 x = _
    rw [D.system.stress C]
  rw [z,map_zero,← eq,← e,map_smul] at f
  have unit : D.p 0 (D.algebra C).vacuum = (D.algebra C).vacuum := D.unit
  rw [unit] at f
  exact e.symm.trans f

def Test : Prop :=
  ∀ d : ℤ, 0 < d → ∀ u ∈ (fixedTheory (g*h)).grading d, B.j.f u ∈ O (D.algebra C)

theorem neutral_test (h : B.Test) :
    ZhuTest.Neutral (D.algebra C) D.toBlocks := by
  let L := D.line C B.stress
  refine ⟨B.project_grade,L.stress,L.product,?_⟩
  intro d p x m e
  obtain ⟨u,rfl⟩ := (B.neutral _).mp e
  apply h d p
  rw [VOA.Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  apply B.j.inj
  rw [B.j.hom.map_L B.j.conformal,map_smul]
  exact (D.algebra C).L_zero_grading _ m

#print axioms self
#print axioms neutral_test
end Placement
end MonsterRoute.Canonical.Quartic
