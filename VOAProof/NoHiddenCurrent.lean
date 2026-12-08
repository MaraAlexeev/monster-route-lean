import DerivativeResidue
import FiniteQuiet
import DoubleRigidity
import Killing24

/-! A silent vector in a copy of the adjoint module would be a
weight-one state with identically zero zeroth mode. Its first mode
and an opposite creation mode would form a Weyl pair on the finite
C₂ quotient. This rules out hidden derivatives in vacuum extensions. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra VOA.Classification.COne.DMCOne Module ModuleVacuum
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)

theorem faithful_current (sf : StronglyFinite V) {x} (m : x ∈ V.grading 1)
    (zero : ∀ u, V.smul x 0 u = 0) : x = 0 := by
  by_contra nx
  obtain ⟨D,inv,rad,unit⟩ := DoubleCover.normalized_of_self sf.vacuum_ne_zero sf.selfDual
  obtain ⟨y,hy,p⟩ := exists_grading_one_pair rad m nx
  have e := InvariantForm.eval_oneMode_grading1 inv
    (show D.Normalized from unit) m hy
  apply current_pair_contradiction V sf.c2Cofinite sf.vacuum_ne_zero x
    ((-D.form x y)⁻¹ • y) _ zero
  rw [V.smul_smul_right,e,inv_smul_smul₀ (neg_ne_zero.mpr p)]

theorem silent_adj (sf : StronglyFinite V) {x} (h : Silent (adjointWeakModule V) x) : x = 0 := by
  have m : x ∈ V.grading 1 := by
    rw [VOA.Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,Int.cast_one,one_smul]
    exact h.1
  apply faithful_current sf m
  intro u
  obtain ⟨n,hn⟩ := h.2 u
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero u x
  let d := max n b.toNat
  rw [V.skew_mode,finsum_eq_sum_of_support_subset _ (s := Finset.range (d+1))]
  · have e := hn d (le_max_left _ _)
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [signCoeff,mul_smul,Y_apply_eq_smul,show -(-(0:ℤ)-1-j)-1 = (j:ℤ) by ring]
    rw [V.T_eq_Lneg1]
    rfl
  intro j hj
  by_contra no
  have l : b ≤ j := by simp only [Finset.mem_coe,Finset.mem_range] at no;unfold d at no;omega
  exact hj (by dsimp only;rw [Y_apply_eq_smul,show -(-(0:ℤ)-1-j)-1 = (j:ℤ) by ring,hb _ l,map_zero,smul_zero,smul_zero])

def closed (S : Submodule ℂ M) : Prop := ∀ u i x, x ∈ S → T.act u i x ∈ S

theorem avoid (x : M) (nx : x ≠ 0) :
    ∃ S : Submodule ℂ M, closed T S ∧ x ∉ S ∧
      ∀ U, closed T U → x ∉ U → S ≤ U → U ≤ S := by
  let p : Set (Submodule ℂ M) := {S | closed T S ∧ x ∉ S}
  have bot : ⊥ ∈ p := ⟨fun _ _ y hy => by rw [show y = 0 from hy,WeakModule.act_def,map_zero]; exact Submodule.zero_mem _,
    fun h => nx h⟩
  have up (c : Set (Submodule ℂ M)) (hc : c ⊆ p) (chain : IsChain (· ≤ ·) c)
      (U) (hu : U ∈ c) : ∃ b ∈ p, ∀ W ∈ c, W ≤ b := by
    have mem := fun y : M => Submodule.mem_sSup_of_directed (z := y) ⟨U,hu⟩ chain.directedOn
    refine ⟨sSup c,⟨?_,?_⟩,fun _ h => le_sSup h⟩
    · intro v k y hy
      obtain ⟨W,h,m⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨W,h,(hc h).1 v k y m⟩
    · intro h
      obtain ⟨W,a,m⟩ := (mem x).mp h
      exact (hc a).2 m
  obtain ⟨W,_,h,m⟩ := zorn_le_nonempty₀ p up _ bot
  exact ⟨W,h.1,h.2,fun _ a b => m ⟨a,b⟩⟩

theorem silent_vanish (sf : StronglyFinite V) {x} (hx : x ∈ generated T) (h : Silent T x) : x = 0 := by
  by_contra nx
  obtain ⟨S,c,n,large⟩ := avoid T x nx
  let U : WeakModule.Submodule' T := ⟨S,c⟩
  let Q := T.quotient U
  have act (u i y) : S.mkQ (T.act u i y) = Q.act u i (S.mkQ y) :=
    (WeakModule.quotient_act_mk T U u i y).symm
  have m := silent_map T h Q S.mkQ act
  apply n
  suffices generated T ≤ S from this hx
  refine iSup_le fun f => iSup_le fun hf => ?_
  let F := S.mkQ.comp f
  have inter : Intertwines Q F := fun u i y => by
    rw [LinearMap.comp_apply,hf,act];rfl
  by_cases z : LinearMap.range F = ⊥
  · rintro _ ⟨y,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun (LinearMap.range_eq_bot.mp z) y)
  have inj := inter.injective sf.simple z
  have l : x ∈ S ⊔ LinearMap.range f := by
    by_contra no
    have t : closed T (S ⊔ LinearMap.range f) := by
      intro u i y hy
      obtain ⟨a,ha,b,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
      rw [WeakModule.act_def,map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (c u i a ha))
        (Submodule.mem_sup_right ⟨_,hf u i v⟩)
    have le := (show LinearMap.range f ≤ S ⊔ LinearMap.range f from le_sup_right).trans
      (large _ t no le_sup_left)
    exact z (LinearMap.range_eq_bot.mpr (LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero S).mpr (le ⟨y,rfl⟩)))
  obtain ⟨a,ha,b,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp l
  have e : F v = S.mkQ x := by
    rw [← eq,map_add,show S.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero S).mpr ha,zero_add];rfl
  rw [← e] at m
  have t := silent_adj sf (silent_pull (adjointWeakModule V) Q F inj inter m)
  exfalso
  exact n ((Submodule.Quotient.mk_eq_zero S).mp (e.symm.trans (by rw [t,map_zero])))

#print axioms faithful_current
#print axioms silent_vanish
end MonsterRoute.Canonical.ZhuTest
