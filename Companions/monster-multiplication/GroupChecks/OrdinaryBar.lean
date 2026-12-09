import SpinCompact
import VOA.Moonshine.NondegLeech
import VOA.Moonshine.PlusWeightOne

/-! Coefficient conjugation on ordinary lattice tensors, with the real
charge sign fixed by the invariant form. -/
noncomputable section
namespace MonsterRoute.AxisClass.Spin
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine VOA.Moonshine.Nondeg
open VOA.Moonshine.InvForm HeisenbergN MvPolynomial
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {r : ℕ}
abbrev Index (r : ℕ) := (ℕ × Fin r) →₀ ℕ

def polyBar (r : ℕ) : FockN r →ₗ⋆[ℂ] FockN r where
  toFun := MvPolynomial.map (starRingEnd ℂ)
  map_add' := map_add _
  map_smul' c x := by rw [smul_eq_C_mul,map_mul,map_C,smul_eq_C_mul]

@[simp] theorem polyBar_coeff (p : FockN r) (d : Index r) :
    (polyBar r p).coeff d = conj (p.coeff d) := by
  exact coeff_map _ _ _

@[simp] theorem polyBar_one : polyBar r 1 = 1 := map_one (MvPolynomial.map _)
@[simp] theorem polyBar_X (x : ℕ × Fin r) : polyBar r (X x) = X x := map_X _ _
@[simp] theorem polyBar_mul (p q : FockN r) : polyBar r (p*q) = polyBar r p * polyBar r q :=
  map_mul (MvPolynomial.map _) _ _

theorem coeff_sigma (d : Index r) (p : FockN r) :
    (sigmaN r p).coeff d = (-1 : ℂ)^d.degree * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q h k => rw [map_add]; simp [h,k,mul_add]
  | monomial m c =>
    rw [show monomial m c = c • monomial m (1:ℂ) by rw [smul_monomial,smul_eq_mul,mul_one],
      map_smul,sigmaN_monomial,coeff_smul,coeff_smul,coeff_smul,coeff_monomial]
    by_cases e : m=d
    · subst m; simp; ring
    simp [e,Ne.symm e]

variable (L : VOA.IntegralLattice.{0})
theorem cocycle_real (a b : L.carrier) : conj (latticeCocycle L a b) = latticeCocycle L a b := by
  simp [latticeCocycle,cocycle]

theorem sign_real (a : L.carrier) : conj (chSign L a) = chSign L a := by
  simp [chSign,cocycle_real]

theorem sign_square (a : L.carrier) : chSign L a * chSign L a = 1 := by
  rw [chSign,mul_mul_mul_comm,neg_one_zpow_mul_self,one_mul]
  exact latticeCocycle_sq L _ _

def chargeBar (L : VOA.IntegralLattice.{0}) : (L.carrier →₀ ℂ) →ₗ⋆[ℂ] (L.carrier →₀ ℂ) where
  toFun f := Finsupp.onFinset f.support (fun a => chSign L a * conj (f a)) (by
    intro a h
    exact Finsupp.mem_support_iff.mpr fun e => h (by simp [e]))
  map_add' f g := by ext a; simp [mul_add]
  map_smul' c f := by ext a; simp; ring

theorem chargeBar_e (a : L.carrier) : chargeBar L (eGen L a) = chSign L a • eGen L a := by
  classical
  ext b
  simp [chargeBar,eGen,Finsupp.single_apply]
  split <;> simp_all

def latBar : LatModuleGen L →ₗ⋆[ℂ] LatModuleGen L :=
  TensorProduct.map (polyBar (rank L)) (chargeBar L)

theorem latBar_state (p : FockN (rank L)) (a : L.carrier) :
    latBar L (latStateGen L p a) = chSign L a • latStateGen L (polyBar _ p) a := by
  rw [latBar,latStateGen,TensorProduct.map_tmul,chargeBar_e,TensorProduct.tmul_smul,latStateGen]

abbrev LC := LatModuleGen L
abbrev coordinates := TensorProduct.equivFinsuppOfBasisLeft
  (N := (L.carrier →₀ ℂ)) (basisMonomials (ℕ × Fin (rank L)) ℂ)

def entry (d : Index (rank L)) (a : L.carrier) : LC L →ₗ[ℂ] ℂ :=
  (Finsupp.lapply a).comp ((Finsupp.lapply d).comp (coordinates L).toLinearMap)

theorem entry_ext {x y : LC L} (h : ∀ d a, entry L d a x = entry L d a y) : x=y :=
  (coordinates L).injective (Finsupp.ext fun d => Finsupp.ext fun a => h d a)

theorem entry_state (d : Index (rank L)) (a b : L.carrier) (p : FockN (rank L)) :
    entry L d a (latStateGen L p b) = p.coeff d * eGen L b a := by
  change tcoeff d (p ⊗ₜ[ℂ] eGen L b) a = _
  rw [tcoeff_tmul,Finsupp.smul_apply,smul_eq_mul]

theorem entry_bar (d : Index (rank L)) (a : L.carrier) (x : LC L) :
    entry L d a (latBar L x) = chSign L a * conj (entry L d a x) := by
  classical
  induction x using induction_latState L with
  | h0 => simp
  | hadd x y h k => rw [map_add,map_add,h,k,map_add,map_add,mul_add]
  | hsmul c x h => rw [map_smulₛₗ,map_smul,h,map_smul,smul_eq_mul,smul_eq_mul,map_mul]; ring
  | hst p b =>
    rw [latBar_state,map_smul,smul_eq_mul,entry_state,entry_state,polyBar_coeff]
    by_cases e : b=a
    · subst b; simp [eGen]
    simp [eGen,Finsupp.single_apply,e,Ne.symm e]

theorem entry_theta (d : Index (rank L)) (a : L.carrier) (x : LC L) :
    entry L d a (thetaLat L x) = (-1:ℂ)^d.degree * entry L d (-a) x := by
  classical
  induction x using induction_latState L with
  | h0 => simp
  | hadd x y h k => rw [map_add,map_add,h,k,map_add,mul_add]
  | hsmul c x h => rw [map_smul,map_smul,h,map_smul,smul_eq_mul,smul_eq_mul]; ring
  | hst p b =>
    rw [thetaLat_latStateGen,entry_state,entry_state,coeff_sigma]
    by_cases e : b = -a
    · subst b; simp [eGen]
    have n : -b ≠ a := fun h => e (neg_eq_iff_eq_neg.mp h)
    simp [eGen,Finsupp.single_apply,e,n,Ne.symm e,Ne.symm n]

theorem latBar_twice (x : LC L) : latBar L (latBar L x) = x := by
  apply entry_ext
  intro d a
  rw [entry_bar,entry_bar,map_mul,sign_real,Complex.conj_conj,← mul_assoc,sign_square,one_mul]

theorem latBar_theta (x : LC L) : thetaLat L (latBar L x) = latBar L (thetaLat L x) := by
  apply entry_ext
  intro d a
  rw [entry_theta,entry_bar,entry_bar,entry_theta,chSign_neg]
  simp only [map_mul,map_pow,map_neg,map_one]
  ring

def Ubar : VPlus →ₗ⋆[ℂ] VPlus where
  toFun x := ⟨latBar leech x.val, (mem_leechVOAPlus_iff _).mpr
    ((latBar_theta leech x.val).trans (congrArg (latBar leech)
      ((mem_leechVOAPlus_iff _).mp x.property)))⟩
  map_add' x y := Subtype.ext (map_add (latBar leech) x.val y.val)
  map_smul' z x := Subtype.ext (map_smulₛₗ (latBar leech) z x.val)

theorem Ubar_coe (x : VPlus) : (Ubar x).val = latBar leech x.val := rfl
theorem Ubar_twice (x : VPlus) : Ubar (Ubar x) = x := Subtype.ext (latBar_twice leech x.val)

#print axioms Ubar_twice
end MonsterRoute.AxisClass.Spin
