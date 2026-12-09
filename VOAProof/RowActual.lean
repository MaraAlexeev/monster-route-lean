import RowPinned
import RowTrace
import RowHorizontal
import RowNormal
import VOA.Huang.FusionProductFiniteness
import VOA.Huang.FusionProductOrdinary

/-! Ordinary cyclic table on the actual modules. The sole restriction
on products concerns one generator against other source summands.
The preliminary residues and the split channels use identical labels. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three VOA.Huang.FusionProduct
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    {J : Type} [Fintype J] [DecidableEq J] [Zero J] {L : J → LWModule U}
    {e : Inclusion U V} {n : ℕ} [NeZero n]

omit [Zero J] [Fintype J] [DecidableEq J] in
theorem ArrayData.channel (a : ArrayData L) (sr : StronglyRational U) (x y z : J) :
    fusion L x y z ≠ 0 ↔ ∃ I : ↥(intertwiningSpace (L x).isMod (L y).isMod (L z).isMod),
      I ≠ 0 := by
  let M := IntertwiningOperator (L x).isMod (L y).isMod (L z).isMod
  have fin : FiniteDimensional ℂ M :=
    finiteDimensional_intertwining_ordinary sr _ _ L a.simple
      (finiteTargets_of_stronglyRational_pbw sr L a.full) (L z) (a.simple z)
  change Module.finrank ℂ M ≠ 0 ↔ ∃ I : M, I ≠ 0
  constructor
  · intro h
    have nt : Nontrivial M := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
    exact exists_ne _
  · rintro ⟨I,nz⟩
    have nt : Nontrivial M := ⟨I,0,nz⟩
    exact (Module.finrank_pos (R := ℂ) (M := M)).ne'

def Horizontal (L : J → LWModule U) (H : ZMod n ↪ J) : Prop :=
  ∀ j y, ∀ I : ↥(intertwiningSpace (L (H 1)).isMod (L (H j)).isMod (L y).isMod),
    I ≠ 0 → y = H (j+1)

theorem actual_table (a : ArrayData L) (sr : StronglyRational U) (pos : Positive L)
    (input : RowHuang U J) (H : ZMod n ↪ J) (zero : H 0 = 0)
    (src : SourceSum e (fun j => L (H j))) (rat : StronglyRational V) (hol : Holomorphic V)
    (support : Horizontal L H) :
    ∃ (b : ZMod n × ZMod n ≃ J) (t : ℕ), t < n ∧
      (∀ j, b (0,j) = H j) ∧
      (∀ x y, ∀ I : ↥(intertwiningSpace (L (b (0,1))).isMod (L (b x)).isMod (L (b y)).isMod),
        I ≠ 0 → y = (0,1) + x) ∧
      (∀ i j : ℕ, i < n → j < n → ∃ k : ℤ,
        (n:ℂ)^2 * ((L (b (i,j))).h - k) = ((n*i*j+i^2*t:ℕ):ℂ)) ∧
      (t = 0 → Supported (fun x => L (b x))) := by
  obtain ⟨D,f,w,law⟩ := a.pinned sr
  have q : Pinned a D := ⟨f,w,law⟩
  obtain ⟨F,counts,S,T⟩ := q.rows input sr pos
  have flat (j) : F.T (H j) = modularTEntry U 0 := by
    obtain ⟨m,h⟩ := source_natural src rat.toStronglyFinite.vacuum_ne_zero j
    rw [T]
    change modularTEntry U (L (H j)).h = _
    rw [h]
    simpa only [zero_add] using integral_shift U 0 m
  have bot : F.T 0 = modularTEntry U 0 := by rw [← zero,flat]
  have phase (x) : F.T x / F.T 0 =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (L x).h) := by
    rw [bot,T]
    change modularTEntry U (L x).h / modularTEntry U 0 = _
    rw [modularTEntry,modularTEntry,← Complex.exp_sub]
    congr 1
    ring
  have live (x y z) : F.N x y z ≠ 0 ↔
      ∃ I : ↥(intertwiningSpace (L x).isMod (L y).isMod (L z).isMod), I ≠ 0 := by
    change (F.n x y z : ℂ) ≠ 0 ↔ _
    rw [counts,Ne, Nat.cast_eq_zero]
    exact a.channel sr x y z
  obtain ⟨B,eq⟩ := F.horizontal H zero (fun j => (flat j).trans bot.symm)
    (by rw [S]; exact q.indicator sr H src rat hol) (by
      intro j y h
      obtain ⟨I,nz⟩ := (live _ _ _).mp h
      exact support j y I nz)
  obtain ⟨b,t,lt,row,gen,res,split⟩ := B.table _ phase
  have line (j) : b (0,j) = H j := by rw [row,eq]
  refine ⟨b,t,lt,line,?_,res,?_⟩
  · intro x y I nz
    have h := (live (b (0,1)) (b x) (b y)).mpr ⟨I,nz⟩
    have same : b (0,1) = B.P.p 0 := by
      rw [row,← B.zero,B.advance,zero_add]
    by_contra ne
    rw [same,gen,ite_eq_right ne] at h
    exact h rfl
  intro z x y u I nz
  have h := (live (b x) (b y) (b u)).mpr ⟨I,nz⟩
  by_contra ne
  rw [split z,ite_eq_right ne] at h
  exact h rfl

#print axioms ArrayData.channel
#print axioms actual_table
end MonsterRoute.Fusion
