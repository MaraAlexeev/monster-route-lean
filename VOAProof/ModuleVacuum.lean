import VacuumCopies

/-! In any weak module, a vector killed by translation generates a
copy of the adjoint module when the VOA is simple and the vector is nonzero. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A}

namespace ModuleVacuum
variable (T : WeakModule V M)

theorem commute (u v : A) (i : ℤ) (x : M) :
    T.act u 0 (T.act v i x) - T.act v i (T.act u 0 x) = T.act (V.smul u 0 v) i x := by
  have h := T.jacobi u v x 0 0 i
  rw [finsum_eq_single _ (0:ℤ) (fun j n => by rw [cbz_zero_left,ite_eq_right n,mul_zero,zero_smul]),
    finsum_eq_single _ (0:ℤ) (fun j n => by rw [cbz_zero_left,ite_eq_right n,zero_smul])] at h
  simpa [negOnePow,WeakModule.act_def] using h

variable {T} {x : M} (hx : T.act V.conformalVector 0 x = 0)
include hx in
theorem regular (u : A) (i : ℤ) (hi : 0 ≤ i) : T.act u i x = 0 := by
  obtain ⟨b,hb⟩ := T.truncation u x
  suffices ∀ d : ℕ, ∀ j : ℤ, 0 ≤ j → b-d ≤ j → T.act u j x = 0 from
    this (b-i).toNat i hi (by omega)
  intro d
  induction d with
  | zero => exact fun j _ h => hb j (by omega)
  | succ d ih =>
    intro j pos ge
    have t := commute T V.conformalVector u (j+1) x
    rw [ih _ (by omega) (by omega),hx,show V.smul V.conformalVector 0 u = V.L (-1) u from rfl,
      act_T_covariance,add_sub_cancel_right] at t
    simp only [WeakModule.act_def,map_zero,sub_self] at t
    have nz : -((j+1:ℤ):ℂ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))
    exact (smul_eq_zero.mp t.symm).resolve_left nz

def create (T : WeakModule V M) (x : M) : A →ₗ[ℂ] M where
  toFun u := T.act u (-1) x
  map_add' := fun _ _ => T.act_add_left _ _ _ _
  map_smul' := by intro c u; rw [WeakModule.act_def,map_smul,mode_smul,LinearMap.smul_apply]; rfl

include hx in
theorem intertwines : Intertwines T (create T x) := by
  intro u i v
  have t := module_iterate0 T u v x i (-1)
  rw [finsum_eq_single _ (0:ℤ)] at t
  · rw [show mode (T.YM u) 0 x = 0 from regular hx _ _ le_rfl,map_zero,smul_zero,sub_zero] at t
    simpa [create,negOnePow] using t
  intro j ne
  rcases lt_or_gt_of_ne ne with lo|hi
  · rw [cbz_apply_neg _ lo,mul_zero,zero_smul]
  rw [show mode (T.YM v) (-1+j) x = 0 from regular hx _ _ (by omega),
    show mode (T.YM u) j x = 0 from regular hx _ _ hi.le,map_zero,map_zero,smul_zero,sub_self,smul_zero]

/-- The sum of all adjoint images is a weak submodule. -/
def generated (T : WeakModule V M) : Submodule ℂ M :=
  ⨆ (f : A →ₗ[ℂ] M) (_ : Intertwines T f), LinearMap.range f

theorem stable (u i) (m : x ∈ generated T) : T.act u i x ∈ generated T := by
  let D := mode (T.YM u) i
  suffices generated T ≤ (generated T).comap D from this m
  refine iSup_le fun f => iSup_le fun h => ?_
  rintro _ ⟨a,rfl⟩
  change T.act u i (f a) ∈ generated T
  rw [← h u i a]
  exact (le_iSup₂_of_le f h le_rfl : LinearMap.range f ≤ generated T) ⟨_,rfl⟩

include hx in
theorem mem : x ∈ generated T := by
  apply (le_iSup₂_of_le (create T x) (intertwines hx) le_rfl :
    LinearMap.range (create T x) ≤ generated T)
  refine ⟨V.vacuum,?_⟩
  exact (T.act_vacuum (-1) x).trans (by simp)

theorem copies (h : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (N : AdmissibleModule V M),
    generated N.toWeakModule = ⊤) : Copies V := by
  intro M _ _ N S s
  apply top_unique
  rw [← h N,generated]
  exact iSup_le fun f => iSup_le fun hf => s f hf

end ModuleVacuum
#print axioms ModuleVacuum.intertwines
end MonsterRoute.Canonical
