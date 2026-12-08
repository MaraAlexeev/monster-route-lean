import InducedFields
import OrbitModes
import OrbitPhase

/-! Identify an acting extension by its ordinary products. Only
the ordinary left unit constraint is used to normalize the
vacuum and conformal modes on induced modules. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Channels
universe v u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}

structure Axis (A : Phases C G) (a : A.Onto) (R : Realization W C)
    (H : VertexOperatorAlgebra V) where
  split : Split (A.row a R) V
  mul : ∀ i j d p u v (l : ℤ),
    H.smul (split.put i u) l (split.put j v) = split.put d ((A.field a R i j d p).val l u v)
  base : D →ₗ[ℂ] (A.row a R 0).carrier
  vac : split.put 0 (base W.vacuum) = H.vacuum
  stress : split.put 0 (base W.conformalVector) = H.conformalVector
  left : ∀ {Z : C} (z : HasInverse Z) (u : D) (k : ℤ) x,
    (R.read (A.invertible a 0) z z ((A.one.inv ▷ Z) ≫ (λ_ Z).hom)).val k (base u) x =
      (R.model Z z).isMod.act u k x

namespace Axis
variable (B : Axis A a R H) (F : Orbit A a R) (N : ℕ)

def modes := B.split.modes F.op N

theorem unit_on (i : G) (u : D) (k : ℤ) (x : (F.row i).carrier) :
    (F.op 0 i i (zero_add _)).val k (B.base u) x =
      (F.row i).isMod.act u k x := by
  have e : (F.move 0 i i (zero_add _)).hom =
      (A.one.inv ▷ _) ≫ (λ_ (F.obj i)).hom := by
    rw [← F.left i,← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,
      id_whiskerRight,Category.id_comp]
  unfold Orbit.op
  rw [e]
  exact B.left _ u k x

theorem integral_on (pos : 0 < N) (u : D) (k : ℤ) (i : G)
    (x : (F.row i).carrier) :
    B.modes F N (B.split.put 0 (B.base u)) (k*N) (RowSum.put (F.row) i x) =
      RowSum.put (F.row) i ((F.row i).isMod.act u k x) := by
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [modes,B.split.single _ _ 0 i i (zero_add _),Int.cast_mul,Int.cast_natCast,
    mul_div_cancel_right₀ _ p,B.unit_on]

theorem ordinary (pos : 0 < N) (u : D) (k : ℤ) (x : RowSum.Space F.row) (i : G) :
    B.modes F N (B.split.put 0 (B.base u)) (k*N) x i =
      (F.row i).isMod.act u k (x i) := by
  nth_rw 1 [← RowSum.total _ x]
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [B.integral_on F N pos,RowSum.same]
  · intro j _ ne
    rw [B.integral_on F N pos,RowSum.off _ ne.symm]
  · simp

theorem vacuum (pos : 0 < N) (k : ℤ) :
    B.modes F N H.vacuum k = if k = -(N:ℤ) then 1 else 0 := by
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [← B.vac]
  by_cases h : phase ((k:ℂ)/N) = 1
  · obtain ⟨l,t⟩ := (phase_integral _).mp h
    have e : k = l*N := by exact_mod_cast (div_eq_iff p).mp t
    have q : l*(N:ℤ) = -(N:ℤ) ↔ l = -1 := by
      rw [← neg_one_mul (N:ℤ),mul_left_inj' (by omega : (N:ℤ) ≠ 0)]
    rw [e,if_congr q rfl rfl]
    apply LinearMap.ext
    intro x
    funext i
    rw [B.ordinary F N pos,WeakModule.act_def,(F.row i).isMod.vacuum_YM,mode_one]
    split <;> rfl
  have ne : k ≠ -(N:ℤ) := fun e => h ((phase_integral _).mpr ⟨-1,by rw [e];push_cast;field_simp⟩)
  have zero : F.char 0 = 1 := F.first
  rw [ite_eq_right ne]
  apply LinearMap.ext
  intro x
  rw [← RowSum.total _ x,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [modes,B.split.single _ _ 0 i i (zero_add _),F.op_zero _ _ _ _ _
    (by rw [zero];exact h),map_zero]

#print axioms ordinary
#print axioms vacuum
end Axis
end MonsterRoute.OppositeTensor.Phases
