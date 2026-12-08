import BottomAtom

/-! Tests on ordinary irreducible bottoms control every weak bottom,
including quotients on which no grading has been chosen. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum VHat VHat.DLM3
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0

def TrivialTops (V : VertexOperatorAlgebra A) : Prop :=
  ∀ P : LWModule V, P.IsIrreducibleLW →
    ∃ x : P.isMod.weight P.h, x ≠ 0 ∧ ∀ d : ℤ, 0 < d →
      ∀ u ∈ V.grading d, mode (P.isMod.YM u) (d-1) x.val = 0

variable (c : C2Cofinite V) (test : TrivialTops V)

include c test in
theorem hit {S : Submodule ℂ M} (b : BottomSpace T S) (n : S ≠ ⊥) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ d : ℤ, 0 < d → ∀ u ∈ V.grading d, mode (T.YM u) (d-1) x = 0 := by
  obtain ⟨U,l,r,s⟩ := b.atom c n
  let pr := voaPBWBottomProjection (parabolicRepOfAMod V (regularAMod V))
  obtain ⟨P,m,⟨f⟩⟩ := isBottomOfIrr_of_simple (simpleAModsRealized_of_C2Cofinite c pr) s
  obtain ⟨x,nx,h⟩ := test P m
  let y : U := f.toLinearEquiv x
  have ny : y ≠ 0 := fun e => nx (f.toLinearEquiv.injective (e.trans (map_zero _).symm))
  refine ⟨y.val,l y.property,fun e => ny (Subtype.ext e),?_⟩
  intro d p u hu
  have z : P.toAMod.ρ (VOA.mk V u) x = 0 := by
    apply Subtype.ext
    exact (actA_mk_apply_coe P.isMod P.isLow u x).trans (by rw [oMod_homogeneous P.isMod hu];exact h d p u hu)
  have t := f.map_ρ (VOA.mk V u) x
  rw [z,map_zero] at t
  rw [← add_zero (d-1),← oLevW_homogeneous T 0 hu]
  exact congrArg U.subtype t.symm

theorem bottomSpace : BottomSpace T (Omega T) where
  bot := le_rfl
  act := by
    intro u x hx
    refine Parity.by_grade V (fun v => oLevW T 0 v x ∈ Omega T)
      (fun _ _ hv => bottom_stable T hx hv) (by simp) ?_ u
    intro a b ha hb
    rw [map_add,LinearMap.add_apply]
    exact add_mem ha hb

include c test in
theorem no_one {x : M} (b : x ∈ Omega T) (e : H x = x) : x = 0 := by
  let S := Omega T ⊓ (H).eigenspace 1
  have m : x ∈ S := ⟨b,End.mem_eigenspace_iff.mpr (by simpa)⟩
  by_contra nx
  have s : BottomSpace T S := by
    refine ⟨inf_le_left,fun u y hy => ⟨(bottomSpace T).act _ _ hy.1,?_⟩⟩
    have w := End.mem_eigenspace_iff.mp hy.2
    rw [one_smul] at w
    refine Parity.by_grade V (fun v => oLevW T 0 v y ∈ (H).eigenspace 1) ?_ (by simp) ?_ u
    · intro d v hv
      rw [End.mem_eigenspace_iff,oLevW_homogeneous T 0 hv,add_zero,energy T hv,w,
        show d-(d-1)-1=0 by omega,Int.cast_zero,zero_smul,zero_add,one_smul]
    · intro a b ha hb
      rw [map_add,LinearMap.add_apply]
      exact add_mem ha hb
  obtain ⟨y,hy,n,h⟩ := hit T c test s (fun z => nx (z.le m))
  exact n ((one_smul ℂ y).symm.trans ((End.mem_eigenspace_iff.mp hy.2).symm.trans
    (h 2 (by decide) _ V.conformal_mem)))

include c test in
theorem vacuum_in_bottom (n : Omega T ≠ ⊥) : ∃ x : M, x ≠ 0 ∧ D x = 0 := by
  obtain ⟨x,hx,nx,zero⟩ := hit T c test (bottomSpace T) n
  refine ⟨x,nx,no_one T c test ?_ ?_⟩
  · intro k u hu i le
    have e := commute T V.conformalVector u i x
    rw [show V.smul V.conformalVector 0 u = V.L (-1) u from rfl,act_T_covariance] at e
    simp only [WeakModule.act_def,hx k u hu i le,map_zero] at e
    have z : (-(i:ℂ)) • mode (T.YM u) (i-1) x = 0 := by
      rcases lt_or_eq_of_le le with lt|rfl
      · rw [hx k u hu (i-1) (by omega),smul_zero]
      rcases lt_trichotomy k 0 with neg|rfl|pos
      · rw [V.positivity _ neg,Submodule.mem_bot] at hu
        simp [hu]
      · simp
      · rw [zero _ pos _ hu,smul_zero]
    rw [z,zero_sub,neg_eq_zero] at e
    exact e
  · have h := energy T V.conformal_mem 0 x
    have a : H x = 0 := zero 2 (by decide) _ V.conformal_mem
    rw [a,map_zero,add_zero] at h
    simpa using h

#print axioms vacuum_in_bottom
end MonsterRoute.Canonical.ZhuTest
