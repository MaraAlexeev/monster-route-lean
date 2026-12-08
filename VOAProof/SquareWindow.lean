import OpenSquare
import Mathlib.RingTheory.TensorProduct.Finite

/-! One finite input-grade window suffices for the full square on
any finite-dimensional family of proposed interior arrows. Its size
is independent of the chosen pair. No numerical cutoff is claimed. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA Module Fractional.Column Pairing
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
variable {A B H : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup H] [Module ℂ H]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {D : Rows C 6} {E : Old C W} {P : Pairing C}

theorem detect_below [FiniteDimensional ℂ H] (C : Stress U vac T) (L : H →ₗ[ℂ] End ℂ A) :
    ∃ b : ℕ, ∀ t, (∀ d : ℤ, 0 ≤ d → d < b → ∀ x ∈ C.grade d, L t x = 0) → L t = 0 := by
  classical
  let K : ℕ → Submodule ℂ H := fun b =>
    { carrier := {t | ∀ d : ℤ, 0 ≤ d → d < b → ∀ x ∈ C.grade d, L t x = 0}
      zero_mem' := by intros d _ _ x _;rw [map_zero,LinearMap.zero_apply]
      add_mem' := by
        intro x y p q d a b z m
        rw [map_add,LinearMap.add_apply,p d a b z m,q d a b z m,add_zero]
      smul_mem' := by
        intro c x p d a b z m
        rw [map_smul,LinearMap.smul_apply,p d a b z m,smul_zero] }
  have h : ∃ n, ∃ b, finrank ℂ (K b) = n := ⟨_,0,rfl⟩
  obtain ⟨b,e⟩ := Nat.find_spec h
  refine ⟨b,fun t p => ?_⟩
  have all (d : ℕ) : t ∈ K (b+d) := by
    have le : K (b+d) ≤ K b := fun _ u i a l => u i a (by omega)
    rwa [Submodule.eq_of_le_of_finrank_le le (e ▸ Nat.find_min' h ⟨b+d,rfl⟩)]
  apply LinearMap.ker_eq_top.mp
  apply eq_top_iff.mpr
  rw [← C.internal.submodule_iSup_eq_top]
  refine iSup_le fun d x m => ?_
  rcases lt_or_ge d 0 with neg|nn
  · rw [C.positive _ neg,Submodule.mem_bot] at m
    rw [m];exact Submodule.zero_mem _
  exact all (d.toNat+1) d nn (by omega) x m

theorem quadratic [FiniteDimensional ℂ H] (C : Stress U vac T)
    (R S : H →ₗ[ℂ] End ℂ A) :
    ∃ b : ℕ, ∀ t, (∀ d : ℤ, 0 ≤ d → d < b → ∀ x ∈ C.grade d, ⁅R t,S t⁆ x = 0) →
      ⁅R t,S t⁆ = 0 := by
  let L : H →ₗ[ℂ] H →ₗ[ℂ] End ℂ A := LinearMap.mk₂ ℂ (fun s t => ⁅R s,S t⁆)
    (by intros;rw [map_add,add_lie]) (by intros;rw [map_smul,smul_lie])
    (by intros;rw [map_add,lie_add]) (by intros;rw [map_smul,lie_smul])
  obtain ⟨b,h⟩ := detect_below C (TensorProduct.lift L)
  exact ⟨b,fun t => h (t ⊗ₜ[ℂ] t)⟩

theorem transpose_map (P : Pairing C) :
    ∃ f : End ℂ A →ₗ[ℂ] End ℂ A, ∀ (K : Part C) m, f (K.J (-m)) = K.reflected P m := by
  have inj : Function.Injective P.B := fun _ _ e => P.ext (fun z => LinearMap.congr_fun e z)
  obtain ⟨r,h⟩ := P.B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let F : End ℂ A → End ℂ A := fun u => -r.comp (u.dualMap.comp P.B)
  have e (u x) : F u x = -r ((P.B x).comp u) := rfl
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ },?_⟩
  · intro u v
    apply LinearMap.ext
    intro x
    rw [LinearMap.add_apply,e,e,e,LinearMap.comp_add,map_add,neg_add]
  · intro c u
    change F (c • u) = c • F u
    apply LinearMap.ext
    intro x
    rw [LinearMap.smul_apply,e,e,LinearMap.comp_smul,map_smul,smul_neg]
  intro K m
  apply LinearMap.ext
  intro x
  change F _ _ = _
  have z : (P.B x).comp (K.J (-m)) = -P.B (K.reflected P m x) := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.comp_apply,LinearMap.neg_apply,K.reflected_at,neg_neg]
  rw [e,z,map_neg,neg_neg]
  exact LinearMap.congr_fun h _

theorem Six.square_window [FiniteDimensional ℂ H] (F : Six D E P)
    (J : ℤ → H →ₗ[ℂ] End ℂ A) :
    ∃ b : ℕ, ∀ I : Interior D E, (∃ t, ∀ m, J m t = I.K.J m) →
      (F.Square I ↔ ∀ d : ℤ, 0 ≤ d → d < b → ∀ x ∈ C.grade d,
        defect P (F.forward I) x = 0) := by
  obtain ⟨f,h⟩ := transpose_map P
  let K : ℤ → (ℂ × H) →ₗ[ℂ] End ℂ A := fun m =>
    (LinearMap.fst ℂ ℂ H).smulRight (E.arrow F.current m) + (J m).comp (LinearMap.snd ℂ ℂ H)
  let L := fun m => K m + f.comp (K (-m))
  obtain ⟨b,w⟩ := quadratic C (L 1) (L (-1))
  refine ⟨b,?_⟩
  rintro I ⟨t,e⟩
  have eq (m) : L m (1,t) = (F.forward I).full P m := by
    have v (k) : K k (1,t) = (F.forward I).J k := by
      change (1:ℂ) • E.arrow F.current k + J k t = _
      rw [one_smul,e]
      rfl
    rw [show L m = K m + f.comp (K (-m)) from rfl,LinearMap.add_apply,LinearMap.comp_apply,v,v,h]
    rfl
  constructor
  · intro s d _ _ x _
    rw [(F.arrows I).check testSix cover_six s,LinearMap.zero_apply]
  intro low
  have z := w (1,t)
  rw [eq,eq] at z
  have v : defect P (F.forward I) = 0 := z low
  exact fun _ _ _ _ => by rw [v,LinearMap.zero_apply]

#print axioms Six.square_window
end MonsterRoute.Seeds
