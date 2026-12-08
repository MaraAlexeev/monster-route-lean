import ShiftWeights
import VOA.Core.SuperNearVOA

/-! Relate lattice shift models to the cyclic rule. In LeanVOA a mode
k/n has the same residue as the eigenphase of the twisting automorphism.
Thus the positive i-th twist uses the coset indexed by 30-i, and the
primitive root for the dual grading is the inverse root. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Neighbour
/-- A concrete obligation for the order-30 shift. The lattice, actual
dual symmetry, exact period and fixed-space equality are already proved. -/
def ShiftSectors : Prop :=
  ∃ ζ : ℂ, IsPrimitiveRoot ζ 30 ∧
    ∀ i : ℕ, 0 < i → i < 30 →
      Sector 30 i shiftEmbedding leechDual (ζ^i)

variable {A B M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup M] [Module ℂ M] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g k : Aut V} {n : ℕ}

/-- Projection onto any different weight annihilates an L₀ eigenvector. -/
theorem twisted_weight (T : TwistedModule k n M) {x : M} {w : ℂ}
    (h : T.YM V.conformalVector n x = w • x) : x ∈ T.weight w := by
  classical
  let := T.isInternal.chooseDecomposition T.weight
  obtain ⟨s,sum,_⟩ := exists_sum_homogProj T.weight x
  rw [← sum]
  apply Submodule.sum_mem
  intro a _
  by_cases eq : a = w
  · subst a; exact homogProj_mem _ _ _
  have comm := homogProj_comm T.weight (T.YM V.conformalVector n)
    (fun b y hy => by rw [T.L0_weight b y hy]; exact (T.weight b).smul_mem _ hy) a x
  rw [h,map_smul,T.L0_weight a _ (homogProj_mem _ _ _)] at comm
  have z := (smul_eq_zero.mp (show (w-a) • homogProj T.weight a x = 0 by
    rw [sub_smul,comm,sub_self])).resolve_left (sub_ne_zero.mpr (Ne.symm eq))
  rw [z]
  exact Submodule.zero_mem _

/-- Intertwining just the fixed modes already forces integral image. -/
theorem range_integral (e : ExtendsFixed g W) (T : TwistedModule k n M) (p : B →ₗ[ℂ] M)
    (act : ∀ u j x, p (W.smul (e.f u) j x) = T.YM u.val ((n:ℤ)*j) (p x)) :
    LinearMap.range p ≤ ⨆ m : ℤ, T.weight (m:ℂ) := by
  rw [LinearMap.range_eq_map,Submodule.map_le_iff_le_comap,
    ← W.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun j x hx => Submodule.mem_iSup_of_mem j ?_
  apply twisted_weight
  have t := act (orbifoldVOA (Subgroup.zpowers g)).conformalVector 1 x
  rw [e.conformal,mul_one] at t
  exact t.symm.trans ((congrArg p (W.L_zero_grading x hx)).trans (map_smul p _ _))

/-- What is still needed from a lattice twisted-module construction. -/
def ModelAt (i : ℕ) (e : ExtendsFixed g W) (z : Aut W) (eigen : ℂ) : Prop :=
  ∃ (M : Type) (_add : AddCommGroup M) (_mod : @Module ℂ M _ _add.toAddCommMonoid)
    (T : TwistedModule (g^i) 30 M) (p : B →ₗ[ℂ] M),
    (∀ S : Submodule ℂ M, (∀ u j x, x ∈ S → T.YM u j x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
    (∀ w, T.weight w ≠ ⊥ ↔ latticeWeight (30-i) w) ∧
    (∀ u j x, p (W.smul (e.f u) j x) = T.YM u.val (30*j) (p x)) ∧
    (∀ x, p (z x) = eigen • p x) ∧
    (∀ x, z x = eigen • x → p x = 0 → x = 0) ∧
    Selected g T (LinearMap.range p)

def ShiftModels : Prop :=
  ∀ i : ℕ, 0 < i → i < 30 →
    ModelAt i shiftEmbedding leechDual (((zeta : ℂ)⁻¹)^i)

theorem shift_sectors_of_models (h : ShiftModels) : ShiftSectors := by
  refine ⟨_,zeta_primitive.inv,?_⟩
  intro i hi lt
  obtain ⟨M,add,modC,T,p,simpM,weights,act,eq,inj,sel⟩ := h i hi lt
  have act' : ∀ u j x, p (leechVOA.smul (shiftEmbedding.f u) j x) =
      T.YM u.val (((30:ℕ):ℤ)*j) (p x) := by simpa only [Nat.cast_ofNat] using act
  refine ⟨M,add,modC,T,p,simpM,?_,act',eq,inj,?_,range_integral _ _ _ act',sel⟩
  · obtain ⟨a,ha,b,c⟩ := positive_spectrum (i := 30-i) (by omega) (by omega)
    simp only [Nat.cast_ofNat]
    exact ⟨a,ha,(weights _).mpr b,fun w hw => c w ((weights w).mp hw)⟩
  · obtain ⟨x,hx,ne⟩ := dual_eigen (30-i)
    have power : (zeta : ℂ)^(30-i) = (zeta : ℂ)⁻¹ ^ i := by
      rw [pow_sub₀ _ (zeta_primitive.ne_zero (by decide)) (by omega : i ≤ 30),zeta_primitive.pow_eq_one,
        one_mul,inv_pow]
    rw [power] at hx
    exact ⟨x,hx,fun z => ne (inj _ hx z)⟩

#print axioms range_integral
#print axioms shift_sectors_of_models
end MonsterRoute.Canonical
