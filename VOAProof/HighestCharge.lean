import IntegralSpectrum

/-! Remove the charge by one mode, then restore it by its opposite.
The intermediate vector is killed by translation and hence creates
a homomorphism from the adjoint representation. -/
noncomputable section
namespace MonsterRoute.Canonical.LatticeData
open VOA VOA.VertexOperatorAlgebra Module VOA.Classification.COne
open VOA.Classification.COne.LatRec
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {L : VOA.IntegralLattice.{0}}
    (d : LatticeData V L)

variable (T : WeakModule V M)

theorem neutral (x : M) (kill : ∀ b i, 0 ≤ i → mode (T.YM (d.h b)) i x = 0) :
    x ∈ ModuleVacuum.generated T := by
  apply ModuleVacuum.mem
  have m := d.omega_mem
  unfold WeakModule.act
  generalize V.conformalVector = z at m ⊢
  induction m using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add,mode_add,LinearMap.add_apply,hu,hv,add_zero]
  | smul c u _ hu => simp only [map_smul,mode_smul,LinearMap.smul_apply,hu,smul_zero]
  | mem u hu =>
    obtain ⟨a,b,rfl⟩ := hu
    rw [module_iterate0 T (d.h a) (d.h b) x (-1) 0]
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    rcases lt_or_ge i 0 with n|p
    · rw [cbz_apply_neg _ n,mul_zero,zero_smul]
    rw [kill b _ (by omega),kill a _ p,map_zero,map_zero,smul_zero,sub_zero,smul_zero]

theorem highest (a : L.carrier) (x : M)
    (pos : ∀ b i, 0 < i → mode (T.YM (d.h b)) i x = 0)
    (wt : ∀ b, mode (T.YM (d.h b)) 0 x = (L.form b a : ℂ) • x) :
    x ∈ ModuleVacuum.generated T := by
  let n := L.form a a
  have van (b : L.carrier) := chg_vanish T (h := d.h b) (u := d.e b) (lam := 1)
    (by rw [one_smul,d.tr]) x (pos b) _ (wt b)
  have u := van a (-n) (by simp [n])
  have v := van (-a) n (by simp [n])
  let y := mode (T.YM (d.e (-a))) (n-1) x
  have mem : y ∈ ModuleVacuum.generated T := by
    apply d.neutral
    intro b i hi
    have h := chg_comm T (d.high b (-a)) i (n-1) x
    rw [sub_eq_iff_eq_add] at h
    dsimp only [y]
    rw [h]
    rcases eq_or_lt_of_le hi with rfl|p
    · rw [wt,zero_add,map_neg,Int.cast_neg,neg_smul,map_smul,neg_add_cancel]
    rw [pos b i p,v _ (by omega),map_zero,smul_zero,add_zero]
  obtain ⟨l,z,nz,top,above⟩ := d.opposite a
  have t := chg_rel T (d.e a) (d.e (-a)) x l n z top above u v
  have m := ModuleVacuum.stable (d.e a) (l-n) mem
  rw [WeakModule.act_def] at m
  unfold y at m
  rw [t] at m
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using
    (ModuleVacuum.generated T).smul_mem z⁻¹ m

private def actLin (x : M) (n : ℤ) : L.carrier →ₗ[ℤ] M :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun b => mode (T.YM (d.h b)) n x
      map_zero' := by simp
      map_add' := by intro a b; simp only [map_add,mode_add,LinearMap.add_apply] }

theorem highest_basis {ι : Type} (b : Basis ι ℤ L.carrier) (w : ι → ℤ) (x : M)
    (pos : ∀ j i, 0 < i → mode (T.YM (d.h (b j))) i x = 0)
    (wt : ∀ j, mode (T.YM (d.h (b j))) 0 x = (w j : ℂ) • x) :
    x ∈ ModuleVacuum.generated T := by
  obtain ⟨a,ha⟩ := d.perfect (b.constr ℤ w)
  apply d.highest T a x
  · intro v i hi
    have z : d.actLin T x i = 0 := b.ext fun j => pos j i hi
    exact LinearMap.congr_fun z v
  · let f : L.carrier →ₗ[ℤ] M :=
      AddMonoidHom.toIntLinearMap
        { toFun := fun v => (L.form v a : ℂ) • x
          map_zero' := by simp
          map_add' := by simp [add_smul] }
    have eq : d.actLin T x 0 = f := by
      apply b.ext
      intro j
      change mode (T.YM (d.h (b j))) 0 x = (L.form (b j) a : ℂ) • x
      rw [wt,ha,Basis.constr_basis]
    exact LinearMap.congr_fun eq

#print axioms highest_basis
end MonsterRoute.Canonical.LatticeData
