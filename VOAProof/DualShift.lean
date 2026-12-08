import VOA.Modules.ContragredientClose

/-! A single endomorphism shifting all weights by a constant has
a transpose on the restricted dual. No compatibility with the
ordinary action is required. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {U : VertexOperatorAlgebra B}
    (R : OrdVModule U M)

def pair : RestrictedDual R →ₗ[ℂ] M →ₗ[ℂ] ℂ where
  toFun := dualPairingFlip R
  map_add' := by intro f h; ext x; simp
  map_smul' := by intro c f; ext x; simp

theorem separates (f h : RestrictedDual R) (e : ∀ x, pair R f x = pair R h x) : f = h :=
  restrictedDual_ext_of_pairing R (fun _ x _ => e x)

def injAt (w : ℂ) := DirectSum.lof ℂ ℂ (fun z => Dual ℂ (R.weight z)) w

def piece (d : ℂ) (S : End ℂ M) (w : ℂ) :
    Dual ℂ (R.weight w) →ₗ[ℂ] RestrictedDual R where
  toFun f := injAt R (w-d) ((pair R (injAt R w f)).comp (S.comp (R.weight (w-d)).subtype))
  map_add' := by intro f h; simp [LinearMap.add_comp]
  map_smul' := by intro c f; simp [LinearMap.smul_comp]

def transpose (d : ℂ) (S : End ℂ M) : End ℂ (RestrictedDual R) :=
  DirectSum.toModule ℂ ℂ _ (piece R d S)

theorem on_piece (d : ℂ) (S : End ℂ M) (w : ℂ) (f : Dual ℂ (R.weight w)) :
    transpose R d S (injAt R w f) = piece R d S w f := by
  exact DirectSum.toModule_lof ℂ (φ := piece R d S) w f

theorem trans_weight (d : ℂ) (S : End ℂ M) {w : ℂ} {f}
    (hf : f ∈ RestrictedDual.weight R w) :
    transpose R d S f ∈ RestrictedDual.weight R (w-d) := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨_,(on_piece R d S w a).symm⟩

theorem off {w z : ℂ} (f : Dual ℂ (R.weight w)) {x : M} (hx : x ∈ R.weight z)
    (ne : w ≠ z) : pair R (injAt R w f) x = 0 := by
  change dualPairing R x (injAt R w f) = 0
  rw [injAt,dualPairing_lof,internalProjTo_eq_zero_of_ne R hx ne,map_zero]

theorem transpose_pair (d : ℂ) (S : End ℂ M)
    (sh : ∀ z x, x ∈ R.weight z → S x ∈ R.weight (z+d))
    (f : RestrictedDual R) (x : M) : pair R (transpose R d S f) x = pair R f (S x) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f h a b => simp only [map_add,LinearMap.add_apply,a,b]
  | of w f =>
    change pair R (transpose R d S (injAt R w f)) x = pair R (injAt R w f) (S x)
    rw [on_piece]
    have all : x ∈ ⨆ z, R.weight z := by rw [R.isInternal.submodule_iSup_eq_top];trivial
    refine Submodule.iSup_induction R.weight
      (motive := fun x => pair R (piece R d S w f) x = pair R (injAt R w f) (S x))
      all ?_ (by simp) (by intro x y a b;rw [map_add,map_add,map_add,a,b])
    intro z y hy
    by_cases eq : w-d = z
    · subst z
      exact dualPairing_lof_self R hy _
    exact (off R _ hy eq).trans (off R f (sh z y hy)
      (fun h => eq (by rw [h,add_sub_cancel_right]))).symm

def transposeLinear (d : ℂ) : End ℂ M →ₗ[ℂ] End ℂ (RestrictedDual R) where
  toFun := transpose R d
  map_add' S T := by
    apply LinearMap.ext
    intro f
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f h a b => rw [map_add,map_add,a,b]
    | of w f =>
      change transpose R d (S+T) (injAt R w f) =
        transpose R d S (injAt R w f) + transpose R d T (injAt R w f)
      rw [on_piece,on_piece,on_piece]
      simp [piece,LinearMap.add_comp,LinearMap.comp_add]
  map_smul' c S := by
    apply LinearMap.ext
    intro f
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f h a b => rw [map_add,map_add,a,b]
    | of w f =>
      change transpose R d (c • S) (injAt R w f) = c • transpose R d S (injAt R w f)
      rw [on_piece,on_piece]
      simp [piece,LinearMap.smul_comp,LinearMap.comp_smul]

#print axioms transpose_pair
end MonsterRoute.Opposite
end
