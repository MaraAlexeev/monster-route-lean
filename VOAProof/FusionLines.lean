import PinnedGrid
import FusionShift
import VOA.Huang.VerlindeFusion

/-! Multiplicity one for a positively labelled family over any finite
abelian group. The only input about individual products is support.
HuangAt records the exact three upstream conclusions used here. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three Matrix Finset VOA.Huang.VerlindeFusion
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {J : Type} [Fintype J] [DecidableEq J] [AddCommGroup J] {L : J → LWModule U}
    {a : ArrayData L} {D : ModularData U J}

def fusion (L : J → LWModule U) (x y z : J) :=
  VOA.fusionRule (L x).isMod (L y).isMod (L z).isMod

def Supported (L : J → LWModule U) : Prop :=
  ∀ x y z, ∀ I : ↥(VOA.intertwiningSpace (L x).isMod (L y).isMod (L z).isMod),
    I ≠ 0 → z = x+y

structure FusionLaws (L : J → LWModule U) (S : Mat J) : Prop where
  unit : ∀ a y, fusion L a 0 y = if y = a then 1 else 0
  vacuum : ∃ σ : J → J, ∀ a b, fusion L a b 0 = if b = σ a then 1 else 0
  eigen : ∀ a z, ∃ d : ℂ, ∀ x, ∑ y, (fusion L a x y : ℂ) * S y z = d * S x z

omit [Fintype J] [DecidableEq J] in
theorem Supported.off (sup : Supported L) (x y z : J) (h : z ≠ x+y) :
    fusion L x y z = 0 := by
  let M := ↥(VOA.intertwiningSpace (L x).isMod (L y).isMod (L z).isMod)
  have van (v : M) : v = 0 := by
    by_contra ne
    exact h (sup x y z v ne)
  have : Subsingleton M := ⟨fun v w => (van v).trans (van w).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- The three LeanVOA conclusions with their hypotheses, restricted to
the given VOA and index type. The upstream import can be checked separately. -/
def HuangAt (U : VertexOperatorAlgebra A) (J : Type) [Fintype J] [DecidableEq J] [AddCommGroup J] : Prop :=
  ∀ D : ModularData U J, VOA.Classification.COne.Nice U →
    ZhuModularityAnalytic D → Irredundant D.Mfam → VOA.Complete D.Mfam →
    Nonempty (ModuleEquiv U (D.Mfam 0).isMod (adjointModule U)) →
    (∀ i j, famFusion D i 0 j = if j = i then 1 else 0) ∧
    (∃ σ : J → J, ∀ i j, famFusion D i j 0 = if j = σ i then 1 else 0) ∧
    (∀ i z, ∃ μ : ℂ, ∀ x, ∑ y, (famFusion D i x y : ℂ) * D.repS y z = μ * D.repS x z)

theorem Pinned.fusion_laws (input : HuangAt U J) (q : Pinned a D) (sr : StronglyRational U) (s : Positive L) :
    FusionLaws L (D.rep ModularGroup.S) := by
  have irr : Irredundant D.Mfam := by rw [q.fam]; exact a.faithful
  have full : VOA.Complete D.Mfam := by rw [q.fam]; exact a.complete
  have vac : Nonempty (ModuleEquiv U (D.Mfam 0).isMod (adjointModule U)) := by
    rw [q.fam]
    exact a.vacuum sr s
  obtain ⟨unit,dual,eig⟩ := input D (a.nice sr s) q.law irr full vac
  have e : famFusion D = fusion L := by
    funext i j k
    unfold famFusion
    rw [q.fam]
    rfl
  rw [e] at unit dual eig
  rw [D.rep_S]
  exact ⟨unit,dual,eig⟩

def count (L : J → LWModule U) (i x : J) := fusion L i x (i+x)

theorem FusionLaws.translations {S : Mat J} (laws : FusionLaws L S) (sup : Supported L) :
    (∀ i, count L i 0 = 1) ∧ (∀ i, count L (-i) i = 1) ∧
      ∃ d : J → J → ℂ, ∀ i, shift (count L) i * S = S * diagonal (d i) := by
  let m := count L
  have unit (i) : m i 0 = 1 := by simp [m,count,laws.unit]
  obtain ⟨σ,dual⟩ := laws.vacuum
  have vac (i) : m (-i) i = 1 := by
    have f : fusion L (-i) (σ (-i)) 0 = 1 := by simp [dual]
    have eq : (0 : J) = -i + σ (-i) := by
      by_contra ne
      rw [sup.off _ _ _ ne] at f
      exact zero_ne_one f
    have e : σ (-i) = i := by
      have b := congrArg (fun y => i+y) eq
      simpa [← add_assoc] using b.symm
    simpa [m,count,e] using f
  choose d hd using laws.eigen
  have eig (i) : shift m i * S = S * diagonal (d i) := by
    ext x y
    rw [shift_mul,Matrix.mul_diagonal,mul_comm _ (d i y),← hd]
    rw [sum_eq_single_of_mem (i+x) (mem_univ _)]
    · rfl
    · intro z _ ne
      rw [sup.off _ _ _ ne,Nat.cast_zero,zero_mul]
  exact ⟨unit,vac,d,eig⟩

omit [AddCommGroup J] in
theorem right_inverse (D : ModularData U J) :
    D.rep ModularGroup.S * D.rep (ModularGroup.S⁻¹) = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

theorem dimension_one (input : HuangAt U J) (a : ArrayData L)
    (sr : StronglyRational U) (s : Positive L) (sup : Supported L) (i x : J) :
    fusion L i x (i+x) = 1 := by
  obtain ⟨D,f,w,law⟩ := a.pinned sr
  have q : Pinned a D := ⟨f,w,law⟩
  obtain ⟨unit,vac,d,eig⟩ := (q.fusion_laws input sr s).translations sup
  exact multiplicities (right_inverse D) unit vac eig i x

#print axioms Pinned.fusion_laws
#print axioms dimension_one
end MonsterRoute.Fusion
