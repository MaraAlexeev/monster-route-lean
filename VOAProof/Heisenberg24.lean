import CurrentTrichotomy

/-! The abelian branch carries 24 pairs of dual Heisenberg currents.
The normalization here uses the mode-one pairing directly. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Module
abbrev Axis := Fin 24
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

structure Frame where
  b : Basis Axis ℂ (V.grading 1)
  d : Axis → V.grading 1
  p : LinearMap.BilinForm ℂ (V.grading 1)
  pair : ∀ u v : V.grading 1, V.smul u 1 v = p u v • V.vacuum
  symm : ∀ u v, p u v = p v u
  separates : ∀ u, u ≠ 0 → ∃ v, p u v ≠ 0
  dual : ∀ i j, p (b i) (d j) = if i = j then 1 else 0
  comm : Comm V
  value : A →ₗ[ℂ] ℂ
  unit : value V.vacuum = 1

theorem frame_exists (sr : StronglyRational V) (comm : Comm V)
    (dim : finrank ℂ (V.grading 1) = 24) : Nonempty (Frame V) := by
  have := V.finrank 1
  obtain ⟨p,pair,symm,nd⟩ := pairing_exists V sr
  let b := Module.finBasisOfFinrankEq ℂ (V.grading 1) dim
  have inj : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    by_contra ne
    obtain ⟨x,hx⟩ := nd u ne
    exact hx (by rw [h]; rfl)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := V.grading 1)).symm).mp inj
  choose d hd using fun j => sur (b.coord j)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ sr.toStronglyFinite.vacuum_ne_zero
  refine ⟨⟨b,d,p,pair,symm,nd,?_,comm,f,hf⟩⟩
  intro i j
  rw [symm,hd]
  exact b.repr_self_apply i j

variable {V} (F : Frame V)

/-- Full oscillator commutation, including the zero modes. -/
theorem Frame.oscillator (u v : V.grading 1) (m n : ℤ) (x : A) :
    V.smul u m (V.smul v n x) - V.smul v n (V.smul u m x) =
      if m+n=0 then ((m:ℂ) * F.p u v) • x else 0 := by
  have t := VHat.mode_commutator_vec V u v x m n
  rw [finsum_eq_single _ 1 (by
    intro i ne
    rcases lt_or_ge i 0 with neg | pos
    · rw [cbz_apply_neg _ neg,zero_smul]
    have z : V.smul u i v = 0 := by
      by_cases e : i = 0
      · subst i; exact congrArg Subtype.val (F.comm u v)
      have g := V.smul_mem_grading u.property v.property i
      rwa [V.positivity _ (by omega),Submodule.mem_bot] at g
    rw [z,PreVertexAlgebra.smul_zero_left,smul_zero])] at t
  rw [t,F.pair,PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_vacuum_left,
    show cbz m 1 = (m:ℂ) by rw [cbz_apply_nonneg _ zero_le_one]; simp [gBinom]]
  split <;> rename_i h
  · rw [ite_eq_left (by omega),smul_smul]
  · rw [ite_eq_right (by omega),smul_zero,smul_zero]

theorem Frame.detect (x : V.grading 1) (h : ∀ i, F.p (F.b i) x = 0) : x = 0 := by
  have e : F.p x = 0 := F.b.ext (fun i => (F.symm _ _).trans (h i))
  by_contra ne
  obtain ⟨v,nz⟩ := F.separates _ ne
  exact nz (by rw [e]; rfl)

theorem Frame.on_basis {B : Type} [AddCommGroup B] [Module ℂ B]
    (f : V.grading 1 →ₗ[ℂ] B) (h : ∀ i, f (F.b i) = 0) (u : V.grading 1) : f u = 0 := by
  have e : f = 0 := F.b.ext h
  rw [e]; rfl

#print axioms frame_exists
#print axioms Frame.oscillator
end MonsterRoute.Canonical
