import NoHiddenCurrent
import LiftBottom

/-! A vacuum-like vector modulo the sum of all vacuum copies lifts
through that sum. The possible off-diagonal L₀ entry is an L₁ image
of weight zero in copies and vanishes by self-duality. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0
local notation "L" => mode (T.YM V.conformalVector) 2

theorem down_nonzero (sf : StronglyFinite V) :
    generated T ≤ (⨆ a : ℂ, ⨆ _ : a ≠ 0, (H).eigenspace a).comap L := by
  let S := (⨆ a : ℂ, ⨆ _ : a ≠ 0, (H).eigenspace a).comap L
  refine iSup_le fun f => iSup_le fun hf => ?_
  rintro _ ⟨u,rfl⟩
  refine Parity.by_grade V (fun v => f v ∈ S) ?_ (by simp)
    (fun a b ha hb => by rw [map_add];exact S.add_mem ha hb) u
  intro k v hv
  by_cases eq : k=1
  · subst k
    have e : V.smul V.conformalVector 2 v = 0 :=
      (VertexOperatorAlgebra.selfDual_iff sf.simple).mp sf.selfDual v hv
    change T.act V.conformalVector 2 (f v) ∈ (⨆ a : ℂ, ⨆ _ : a ≠ 0, (H).eigenspace a)
    rw [← hf,e,map_zero]
    exact zero_mem _
  have ne : ((k-1:ℤ):ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  apply (le_iSup (fun a : ℂ => ⨆ _ : a ≠ 0, (H).eigenspace a) ((k-1:ℤ):ℂ))
  apply (le_iSup (fun _ : ((k-1:ℤ):ℂ) ≠ 0 => (H).eigenspace ((k-1:ℤ):ℂ)) ne)
  rw [End.mem_eigenspace_iff,energy T V.conformal_mem]
  have h : H (f v) = (k:ℂ) • f v := by
    change T.act V.conformalVector 1 (f v) = _
    rw [← hf,show V.smul V.conformalVector 1 v = (k:ℂ) • v from V.L_zero_grading v hv,map_smul]
  rw [h,map_smul]
  push_cast
  module

theorem lower_lift (x : M) (hx : H x ∈ generated T)
    (lo : ∀ k u, u ∈ V.grading k → ∀ i, k ≤ i → mode (T.YM u) i x ∈ generated T) :
    ∃ y ∈ generated T, x-y ∈ Omega T ∧ D (H (x-y)) = 0 := by
  obtain ⟨_,⟨y,hy,rfl⟩,v,hv,e⟩ := Submodule.mem_sup.mp (spectrum T hx).2
  refine ⟨y,hy,?_,by rw [map_sub,← e,add_sub_cancel_left];exact hv⟩
  intro k u hu i le
  rcases lt_or_ge i 0 with neg|nn
  · rw [V.positivity k (by omega),Submodule.mem_bot] at hu
    simp [hu]
  apply negative T (d := k-i-1) ?_ (by omega)
  · rw [energy T hu,map_sub (H),← e,add_sub_cancel_left,
      show mode (T.YM u) i v = 0 from ModuleVacuum.regular (T := T) (x := v) hv u i nn,add_zero]
  · rw [map_sub]
    exact (generated T).sub_mem (lo k u hu i le) (stable u i hy)

theorem no_extension (sf : StronglyFinite V) (x : M) (bot : x ∈ Omega T)
    (dx : D x ∈ generated T) (zero : D (H x) = 0) : x ∈ generated T := by
  have e := commute T V.conformalVector V.conformalVector 2 x
  rw [show V.smul V.conformalVector 0 V.conformalVector = V.L (-1) V.conformalVector from rfl,
    act_T_covariance] at e
  simp only [WeakModule.act_def,bot 2 _ V.conformal_mem 2 le_rfl,map_zero,zero_sub] at e
  have h : H (H x) = 0 := ModuleVacuum.regular (T:=T) zero _ _ (by decide)
  have k : L (D x) = (2:ℂ) • H x := by simpa using e
  have z : L (D x) = 0 := by
    apply (Submodule.disjoint_def.mp (iSupIndep_def.mp (H).eigenspaces_iSupIndep 0)) _ _ (down_nonzero T sf dx)
    rw [End.mem_eigenspace_iff,k,map_smul,h,smul_zero,zero_smul]
  have ex := (smul_eq_zero.mp (k.symm.trans z)).resolve_left (by norm_num : (2:ℂ) ≠ 0)
  exact ModuleVacuum.mem (silent_vanish T sf dx (silent_derivative T ex))

theorem lift_vacuum (sf : StronglyFinite V) (x : M)
    (hx : H x ∈ generated T) (dx : D x ∈ generated T)
    (lo : ∀ k u, u ∈ V.grading k → ∀ i, k ≤ i → mode (T.YM u) i x ∈ generated T) :
    x ∈ generated T := by
  obtain ⟨y,hy,b,h⟩ := lower_lift T x hx lo
  have m := no_extension T sf _ b (by rw [map_sub];exact (generated T).sub_mem dx (stable _ _ hy)) h
  simpa using (generated T).add_mem m hy

#print axioms lift_vacuum
end MonsterRoute.Canonical.ZhuTest
