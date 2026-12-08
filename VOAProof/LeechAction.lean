import QuietInversion
import ExponentialGeneration

/-! Recover a lattice permutation from the joint spectrum of current zero modes.
Each charge has a unique lowest line. Comparing the two directions of a
symmetry gives equality of the lowest weights. -/
noncomputable section
namespace MonsterRoute.Canonical.Lifts
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie HeisenbergN
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "Λ" => leech.carrier
local notation "E" => latChargeGen leech
local notation "H" => hSt leech
local notation "P" => coordEα leech
local notation "B" => leech.form
local notation "G" => Aut leechVOA

theorem currents : leechVOA.grading 1 ≤ Submodule.span ℂ (Set.range H) := by
  rw [leechVOA_grading_one]
  rintro _ ⟨p,hp,rfl⟩
  rw [gradingZN_of_nonneg (by decide)] at hp
  have incl : Submodule.span ℂ (Set.range fun i : Fin leech.rank => (MvPolynomial.X ((0 : ℕ),i) : FockN leech.rank)) ≤ (Submodule.span ℂ (Set.range H)).comap (mkEα leech 0) := by
    apply Submodule.span_le.mpr
    exact Set.range_subset_iff.mpr (fun i : Fin leech.rank => by
      change mkEα leech 0 (MvPolynomial.X ((0 : ℕ),i)) ∈ Submodule.span ℂ (Set.range H)
      have t := heisSt_mem_span_hSt leech leech_posDef i
      rw [heisSt,wordStateLatGen_eq,wordStateN_cons,wordStateN_nil,mul_one] at t
      rw [mkEα_apply]
      exact t)
  exact incl (gradingWN_one_le leech hp)

theorem spectrum {u} (hu : u ∈ leechVOA.grading 1) :
    ∃ f : Λ →+ ℂ, ∀ a x, x ∈ chargeSec leech a → leechVOA.smul u 0 x = f a • x := by
  have t := currents hu
  clear hu
  induction t using Submodule.span_induction with
  | zero => exact ⟨0,by simp [PreVertexAlgebra.smul_zero_left]⟩
  | mem v hv =>
    obtain ⟨b,rfl⟩ := hv
    refine ⟨(Int.castAddHom ℂ).comp (B b).toAddMonoidHom,?_⟩
    rintro a _ ⟨q,rfl⟩
    rw [mkEα_apply]
    exact smul_hSt_zero_latStateGen leech leech_even leech_posDef b q a
  | add _ _ _ _ ih jh =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨k,t⟩ := jh
    exact ⟨f+k,fun a x hx => by rw [PreVertexAlgebra.smul_add_left,h a x hx,t a x hx,AddMonoidHom.add_apply,add_smul]⟩
  | smul c _ _ ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨c • f,fun a x hx => by rw [PreVertexAlgebra.smul_smul_left,h a x hx,AddMonoidHom.smul_apply,smul_assoc]⟩

theorem exp_ne (a : Λ) : E a ≠ 0 := by
  intro h
  have t := congrArg (P a) h
  simp [latChargeGen,latStateGen,coordEα_apply,vacuumN] at t

theorem separates {a b : Λ} (h : ∀ t, (B t a : ℂ) = B t b) : a = b := by
  by_contra ne
  have e := leech_posDef (a-b) (sub_ne_zero.mpr ne)
  rw [map_sub,sub_eq_zero.mpr (Int.cast_injective (h _))] at e
  exact lt_irrefl _ e

theorem transported (g : G) (t : Λ) :
    ∃ f : Λ →+ ℂ, ∀ a x, x ∈ chargeSec leech a → ∀ b, P b (g x) ≠ 0 → (B t b : ℂ) = f a := by
  obtain ⟨f,h⟩ := spectrum (g⁻¹.map_grading (hSt_mem_gradingLatGen leech t))
  refine ⟨f,fun a x hx b ne => ?_⟩
  have z := congrArg g (h a x hx)
  rw [g.map_smul',← Aut.mul_apply,mul_inv_cancel,map_smul] at z
  change leechVOA.smul (H t) 0 (g x) = _ at z
  have p := congrArg (P b) z
  erw [coordEα_smul_hSt_zero leech leech_even leech_posDef,map_smul] at p
  exact smul_left_injective ℂ ne p


theorem support_exists (g : G) (a : Λ) : ∃ b, P b (g (E a)) ≠ 0 := by
  by_contra! h
  exact exp_ne a (g.toLinearEquiv.injective ((eq_zero_of_coordEα leech h).trans (map_zero g.toLinearEquiv).symm))

def image (g : G) (a : Λ) := (support_exists g a).choose

theorem support_ne (g : G) (a : Λ) : P (image g a) (g (E a)) ≠ 0 :=
  (support_exists g a).choose_spec

theorem sector (g : G) {a : Λ} {x} (hx : x ∈ chargeSec leech a) :
    g x ∈ chargeSec leech (image g a) := by
  apply mem_chargeSec_of_coordEα
  intro b ne
  by_contra nz
  apply ne
  apply separates
  intro t
  obtain ⟨_,h⟩ := transported g t
  exact (h a x hx b nz).trans (h a _ (mem_chargeSec leech a _) _ (support_ne g a)).symm

theorem image_spec (g : G) {a b : Λ} (h : g (E a) ∈ chargeSec leech b) : image g a = b := by
  by_contra ne
  exact support_ne g a (coordEα_of_mem_chargeSec' leech ne h)

@[simp] theorem image_one (a : Λ) : image 1 a = a :=
  image_spec _ (mem_chargeSec leech a _)

@[simp] theorem image_mul (g k : G) (a : Λ) : image (g*k) a = image g (image k a) :=
  image_spec _ (sector g (sector k (mem_chargeSec leech a _)))

@[simp] theorem image_inv (g : G) (a : Λ) : image g⁻¹ (image g a) = a := by
  rw [← image_mul,inv_mul_cancel,image_one]

@[simp] theorem image_add (g : G) (a b : Λ) : image g (a+b) = image g a + image g b := by
  apply separates
  intro t
  obtain ⟨f,h⟩ := transported g t
  have z (c) := h c _ (mem_chargeSec leech c _) _ (support_ne g c)
  rw [map_add,Int.cast_add,z,z,z,map_add]

theorem weight_le (g : G) (a : Λ) : halfNorm leech (image g a) ≤ halfNorm leech a := by
  have m : g (E a) ∈ leechVOA.grading (halfNorm leech a) :=
    g.map_grading (latChargeGen_mem_grading leech a)
  have p := Triplet.coordEα_gradingLatGen leech _ (image g a) m
  by_contra! h
  rw [gradingZN_of_neg (sub_neg.mpr h)] at p
  exact support_ne g a p

@[simp] theorem weight (g : G) (a : Λ) : halfNorm leech (image g a) = halfNorm leech a :=
  le_antisymm (weight_le g a) (by simpa using weight_le g⁻¹ (image g a))

@[simp] theorem pairing (g : G) (a b : Λ) : B (image g a) (image g b) = B a b := by
  have t := weight g (a+b)
  rw [image_add,halfNorm_add leech leech_even,halfNorm_add leech leech_even,weight,weight] at t
  exact add_left_cancel t

theorem line (g : G) (a : Λ) : ∃ c : ℂ, g (E a) = c • E (image g a) := by
  apply exists_smul_of_grading_of_charge
  · rw [weight]
    exact g.map_grading (latChargeGen_mem_grading leech a)
  · exact sector g (mem_chargeSec leech a _)

def scalar (g : G) (a : Λ) := (line g a).choose
theorem on_exp (g : G) (a : Λ) : g (E a) = scalar g a • E (image g a) := (line g a).choose_spec
theorem scalar_ne (g : G) (a : Λ) : scalar g a ≠ 0 := by
  intro h
  apply exp_ne a
  apply g.toLinearEquiv.injective
  rw [on_exp,h,zero_smul,map_zero]

#print axioms pairing
#print axioms on_exp
end MonsterRoute.Canonical.Lifts
