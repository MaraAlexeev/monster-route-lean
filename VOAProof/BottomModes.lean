import ParityQuotient
import VOA.Modules.ZhuVermaAnArchZeroModeLaw
import VOA.Modules.ZhuVermaAnArchVModQuot

/-! If every positive weight lies in Zhu's O-space, a bottom
vector generates a vacuum copy. This works on arbitrary weak
modules, including quotients without any chosen grading. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0

/-- Vanishing of the positive-weight classes in Zhu's algebra. -/
def Vanishes (V : VertexOperatorAlgebra A) : Prop :=
  ∀ k : ℤ, 0 < k → V.grading k ≤ O V

theorem energy {k : ℤ} {u : A} (hu : u ∈ V.grading k) (i : ℤ) (x : M) :
    H (mode (T.YM u) i x) = ((k-i-1:ℤ):ℂ) • mode (T.YM u) i x + mode (T.YM u) i (H x) := by
  have h := L0_commutator_raw T u x i
  have e : V.smul V.conformalVector 1 u = (k:ℂ) • u := V.L_zero_grading u hu
  have d := act_T_covariance T u (1+i) x
  rw [show 1+i-1 = i by omega] at d
  rw [show V.smul V.conformalVector 0 u = V.L (-1) u from rfl,e,map_smul,mode_smul,
    LinearMap.smul_apply,show mode (T.YM (V.L (-1) u)) (1+i) x = _ from d,
    WeakModule.act_def,← add_smul] at h
  rw [sub_eq_iff_eq_add.mp h]
  congr 2
  push_cast
  ring

theorem bottom_zero (h : Vanishes V) {x : M} (hx : x ∈ Omega T) {k : ℤ} (pos : 0 < k)
    {u : A} (hu : u ∈ V.grading k) : mode (T.YM u) (k-1) x = 0 := by
  have e := O_annihilates_Omega T (h k pos hu) hx
  rwa [oLevW_homogeneous T 0 hu,add_zero] at e

theorem bottom_energy (h : Vanishes V) {x : M} (hx : x ∈ Omega T) : H x = 0 :=
  bottom_zero T h hx (by decide : (0:ℤ) < 2) V.conformal_mem

theorem energy_of_stress (stress : V.conformalVector ∈ O V) {x : M} (hx : x ∈ Omega T) : H x = 0 := by
  have e := O_annihilates_Omega T stress hx
  rw [oLevW_homogeneous T 0 V.conformal_mem,add_zero] at e
  exact e

theorem translation_of_zero (stress : V.conformalVector ∈ O V) {x : M} (hx : x ∈ Omega T)
    (zero : ∀ k : ℤ, 0 < k → ∀ u ∈ V.grading k, mode (T.YM u) (k-1) x = 0) : D x = 0 := by
  have m : D x ∈ Omega T := by
    intro k u hu i le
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
  have a := energy T V.conformal_mem 0 x
  rw [energy_of_stress T stress m,energy_of_stress T stress hx,map_zero,add_zero] at a
  simpa using a.symm

theorem bottom_translation (h : Vanishes V) {x : M} (hx : x ∈ Omega T) : D x = 0 :=
  translation_of_zero T (h 2 (by decide) V.conformal_mem) hx
    (fun _ p _ m => bottom_zero T h hx p m)

#print axioms bottom_translation
end MonsterRoute.Canonical.ZhuTest
