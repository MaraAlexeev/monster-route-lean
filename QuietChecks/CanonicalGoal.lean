import ReportCurrent
import PrimeCanonical
import MirrorResult
import MirrorSupports

/-! One canonical table suffices for the three subdivision applications.
The same fusion computation gives all product lines, fixes the overlaps
over the base and computes inversion. Reflection only needs the ordinary
single-coset construction at an occupied reflecting weight. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Module
open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

variable {D : Data} {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}

theorem report_dimensions (r : Report (Shared D) n U L)
    (rat : AdmissiblyRational U.V) (law : Fusion.HuangAt U.V (Label n)) (i j : Label n) :
    fusionRule (L i).isMod (L j).isMod (L (i+j)).isMod = 1 := by
  let a : Fusion.ArrayData L :=
    ⟨r.ordinary.simple,r.ordinary.full,r.ordinary.faithful⟩
  exact Fusion.dimension_one law a (r.strong rat)
    (fun x w live le => (r.positive x w live le).1) r.given.fusion i j

theorem report_grid (r : Report (Shared D) n U L)
    (rat : AdmissiblyRational U.V) (law : Fusion.HuangAt U.V (Label n)) :
    SplitFusion (U := U) L := by
  refine ⟨r.ordinary.simple,r.ordinary.full,r.ordinary.faithful,?_,r.given.fusion⟩
  intro i j
  let B := ↥(intertwiningSpace (L i).isMod (L j).isMod (L (i+j)).isMod)
  have h : finrank ℂ B = 1 := report_dimensions r rat law i j
  have nt : Nontrivial B := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ B by rw [h]; decide)
  exact exists_ne (0 : B)

theorem report_unique (r : Report (Shared D) n U L)
    (rat : AdmissiblyRational U.V) (law : Fusion.HuangAt U.V (Label n))
    (K : AddSubgroup (Label n)) : UniqueOver U L K := by
  intro X Y A B sx sy
  apply (A.plain sx).compare_over (B.plain sy)
  intro i j a b p q
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' a p).mp
    (report_dimensions r rat law i.val j.val) b
  have nz : c ≠ 0 := by intro z; apply q; rw [← h,z,zero_smul]
  exact ⟨Units.mk0 c nz,h.symm⟩

/-- The ordinary coset is only requested when the base is quiet and
the distinguished module has the exact reflecting weight. -/
def NeededCoset (D : Data) : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V), 1 < n →
    Report (Shared D) n U L → U.quiet →
    (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥ → OneCoset (U := U) L

theorem canonical_goal {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (tables : CanonicalTables D)
    (input : ∀ (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V),
      Report (Shared D) n U L → AdmissiblyRational U.V ∧ Fusion.HuangAt U.V (Label n))
    (coset : NeededCoset D) : Goal G := by
  apply from_canonical iso tables
  · intro n _ U L r d e p _ _ _
    exact report_unique r (input n U L r).1 (input n U L r).2 _
  · intro n _ U L big r quiet w
    obtain ⟨j,h⟩ := w
    obtain ⟨k,eq⟩ := r.ordinary.residue (1,j) _ h
    simp only [one_mul] at eq
    have same := ground_label j k eq
    subst j
    exact single_mirror (report_grid r (input n U L r).1 (input n U L r).2)
      (coset n U L big r quiet h) quiet h
  · apply report_current
    intro p _ _ U L r
    exact input p U L r

/-- Only ask for the two local inputs on the very table produced at
the canonical fixed algebra, after type zero and support are known. -/
def LocalData : Data :=
  fun n _ U L => AdmissiblyRational U.V ∧
    (U.quiet → (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥ → OneCoset (U := U) L)

theorem local_goal {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (tables : CanonicalTables LocalData)
    (huang : ∀ (m : ℕ) [NeZero m] (V : Obj), Fusion.HuangAt V.V (Label m)) :
    Goal G := by
  refine canonical_goal iso tables ?_ ?_
  · intro m _ V K r
    exact ⟨r.given.extra.1,huang m V⟩
  · intro m _ V K _ r
    exact r.given.extra.2

#print axioms local_goal
#print axioms report_grid
#print axioms report_unique
#print axioms canonical_goal
end MonsterRoute.Canonical.Subdivision
