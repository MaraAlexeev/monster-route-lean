import OrdinaryRegular

/-! One vector killed by translation in each ordinary irreducible
suffices for full admissible rationality and holomorphicity. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

def HasVacuum (P : LWModule V) : Prop :=
  ∃ x : P.carrier, x ≠ 0 ∧ P.isMod.act V.conformalVector 0 x = 0

theorem trivial_top (P : LWModule V) (ir : P.IsIrreducibleLW) (live : HasVacuum P) :
    ∃ x : P.isMod.weight P.h, x ≠ 0 ∧ ∀ d : ℤ, 0 < d →
      ∀ u ∈ V.grading d, mode (P.isMod.YM u) (d-1) x.val = 0 := by
  obtain ⟨x,nx,d⟩ := live
  let T := P.isMod.toWeakModule
  let H := mode (T.YM V.conformalVector) 1
  have top : generated T = ⊤ := (ir.2 (copiesSub T)).resolve_left
    (fun z => nx (z.le (ModuleVacuum.mem (T:=T) d)))
  have m : x ∈ P.isMod.weight 0 := eigenvector_mem_weight _ (by
    rw [zero_smul]
    exact ModuleVacuum.regular (T:=T) d _ _ (by decide))
  obtain ⟨k,e⟩ := P.isLow 0 (fun z => nx (z.le m))
  have h : P.h ∈ Set.range (fun n : ℕ => (n:ℂ)) := by
    by_contra no
    obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.realized
    exact ny ((Submodule.disjoint_def.mp (H.eigenspaces_iSupIndep.disjoint_biSup no)) y
      (End.mem_eigenspace_iff.mpr (P.isMod.L0_weight _ _ hy))
      (spectrum T (show y ∈ generated T from top.ge trivial)).1)
  obtain ⟨l,eq⟩ := h
  change (l:ℂ) = P.h at eq
  rw [← eq] at e
  have t : (0:ℕ) = l+k := by exact_mod_cast e
  have z : P.h = 0 := by rw [← eq,show l=0 by omega,Nat.cast_zero]
  exact ⟨⟨x,z.symm ▸ m⟩,fun q => nx (congrArg Subtype.val q),
    fun _ pos _ _ => ModuleVacuum.regular (T:=T) d _ _ (by omega)⟩

theorem vacuum_regular (sf : StronglyFinite V)
    (test : ∀ P : LWModule V, P.IsIrreducibleLW → HasVacuum P) :
    StronglyRational V ∧ Holomorphic V :=
  ordinary_regular sf (fun P ir => trivial_top P ir (test P ir))

#print axioms vacuum_regular
end MonsterRoute.Canonical.ZhuTest
