import LeechAction

/-! No order doubling for a lift without fixed currents. Multiply one
charged line around its orbit in the twisted group algebra. Rotating the
product preserves it because the total charge is fixed and hence zero. -/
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

open VOA.IntegralLattice
local notation "ε" => latticeCocycle leech

def action : G →* (Λ ≃ₗ[ℤ] Λ) where
  toFun g :=
    AddEquiv.toIntLinearEquiv ({
      toFun := image g
      invFun := image g⁻¹
      left_inv := image_inv g
      right_inv := fun a => by rw [← image_mul,mul_inv_cancel,image_one]
      map_add' := image_add g } : Λ ≃+ Λ)
  map_one' := LinearEquiv.ext image_one
  map_mul' g k := LinearEquiv.ext (image_mul g k)

@[simp] theorem image_zero (g : G) : image g 0 = 0 := map_zero (action g)
@[simp] theorem image_neg (g : G) (a : Λ) : image g (-a) = -image g a := map_neg (action g) a

theorem determines {g k : G} (h : ∀ a, g (E a) = k (E a)) : g = k := by
  let S := LinearMap.ker (g.toLinearEquiv.toLinearMap - k.toLinearEquiv.toLinearMap)
  have mem (x) : x ∈ S ↔ g x = k x := by
    simp [S,sub_eq_zero]
  have t := Neighbour.exponential_generation leech leech_even leech_posDef S
    (fun a => (mem _).mpr (h a)) (by
      intro u hu v hv n
      apply (mem _).mpr
      change g (leechVOA.smul u n v) = k (leechVOA.smul u n v)
      rw [g.map_smul',k.map_smul',(mem _).mp hu,(mem _).mp hv])
  exact Aut.ext (LinearEquiv.ext fun x => (mem x).mp (by rw [t]; trivial))

theorem factors (g : G) (a b : Λ) :
    ε a b * scalar g (a+b) = scalar g a * scalar g b * ε (image g a) (image g b) := by
  have t := congrArg g (smul_latChargeGen leech leech_even leech_posDef a b)
  change g (leechVOA.smul _ _ _) = _ at t
  rw [g.map_smul',map_smul,on_exp,on_exp,on_exp,image_add,
    PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_right] at t
  have j : leechVOA.smul (E (image g a)) (-(B a b)-1) (E (image g b)) =
      ε (image g a) (image g b) • E (image g a + image g b) := by
    rw [← pairing g a b]
    exact smul_latChargeGen leech leech_even leech_posDef _ _
  rw [j,smul_smul,smul_smul,smul_smul] at t
  exact smul_left_injective ℂ (exp_ne _) t.symm

@[simp] theorem scalar_zero (g : G) : scalar g 0 = 1 := by
  have t := factors g 0 0
  simp only [image_zero,add_zero,latticeCocycle_zero_left,one_mul,mul_one] at t
  exact mul_left_cancel₀ (scalar_ne g 0) (t.symm.trans (mul_one _).symm)

theorem on_current (g : G) (a : Λ) : g (H a) = H (image g a) := by
  have t := congrArg g (Neighbour.recover_current leech leech_even leech_posDef a)
  change g (leechVOA.smul _ _ _) = _ at t
  have j : leechVOA.smul (E (image g a)) (-(B a (-a))-2) (E (image g (-a))) =
      ε (image g a) (image g (-a)) • H (image g a) := by
    rw [← pairing g a (-a),image_neg]
    exact Neighbour.recover_current leech leech_even leech_posDef _
  rw [g.map_smul',map_smul,on_exp,on_exp,PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_right,j,
    smul_smul,smul_smul,← factors,add_neg_cancel,scalar_zero,mul_one] at t
  exact smul_right_injective _ (latticeCocycle_ne_zero leech a (-a)) t.symm

def Free (g : G) := ∀ a, image g a = a → a = 0

theorem free_of_quiet {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : G} (e : ExtendsFixed g V) (q : V.grading 1 = ⊥) : Free g := by
  intro a h
  by_contra ne
  have fix := on_current g a
  rw [h] at fix
  refine fixed_survives e (hSt_mem_gradingLatGen leech a) ?_ fix q
  intro z
  have t := smul_hSt_zero_latStateGen leech leech_even leech_posDef a (vacuumN _) a
  rw [z,PreVertexAlgebra.smul_zero_left] at t
  exact (smul_ne_zero (Int.cast_ne_zero.mpr (leech_posDef a ne).ne') (exp_ne a)) t.symm

private def prod (x y : Λ × ℂ) : Λ × ℂ := (x.1+y.1, x.2*y.2*ε x.1 y.1)
private def move (g : G) (x : Λ × ℂ) : Λ × ℂ := (image g x.1,x.2*scalar g x.1)

private theorem assoc (x y z) : prod x (prod y z) = prod (prod x y) z := by
  apply Prod.ext
  · exact (add_assoc _ _ _).symm
  · simp only [prod]
    linear_combination -(x.2*y.2*z.2) * latticeCocycle_cocycleLaw leech x.1 y.1 z.1

private theorem distribute (g : G) (x y) : move g (prod x y) = prod (move g x) (move g y) := by
  apply Prod.ext
  · exact image_add g _ _
  · simp only [move,prod]
    linear_combination (x.2*y.2) * factors g x.1 y.1

private theorem compose (g k : G) (x) : move g (move k x) = move (g*k) x := by
  have t := on_exp (g*k) x.1
  rw [Aut.mul_apply,on_exp,map_smul,on_exp,smul_smul,image_mul] at t
  have p := smul_left_injective ℂ (exp_ne _) t
  simp only [move,image_mul,mul_assoc,p]

private def orbit (g : G) (a : Λ) : ℕ → Λ × ℂ
  | 0 => (0,1)
  | n+1 => prod (orbit g a n) (move (g^n) (a,1))

private theorem nonzero (g : G) (a : Λ) (n : ℕ) : (orbit g a n).2 ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    exact mul_ne_zero (mul_ne_zero ih (mul_ne_zero one_ne_zero (scalar_ne _ _))) (latticeCocycle_ne_zero _ _ _)

private theorem rotate (g : G) (a : Λ) (n : ℕ) :
    prod (a,1) (move g (orbit g a n)) = prod (orbit g a n) (move (g^n) (a,1)) := by
  induction n with
  | zero =>
    have t := on_exp 1 a
    rw [image_one] at t
    have k : scalar 1 a = 1 := smul_left_injective ℂ (exp_ne a) (t.symm.trans (one_smul ℂ _).symm)
    simp [orbit,prod,move,k,latticeCocycle_zero_left,latticeCocycle_zero_right]
  | succ n ih =>
    rw [orbit,distribute,assoc,ih,compose,← pow_succ']

theorem period {g : G} (free : Free g) (n : ℕ) : g^n = 1 ↔ action g ^ n = 1 := by
  rw [← map_pow]
  refine ⟨fun h => by rw [h,map_one],fun h => determines fun a => ?_⟩
  have p : image (g^n) a = a := DFunLike.congr_fun h a
  have t := rotate g a n
  have eq := congrArg Prod.fst t
  simp only [prod,move,p] at eq
  have z := free _ (add_left_cancel (eq.trans (add_comm _ _)))
  have u := congrArg Prod.snd t
  simp only [prod,move,p,z,image_zero,scalar_zero,mul_one,one_mul,latticeCocycle_zero_left,
    latticeCocycle_zero_right] at u
  have c : scalar (g^n) a = 1 := mul_left_cancel₀ (nonzero g a n) (u.symm.trans (mul_one _).symm)
  rw [on_exp,p,c,one_smul]
  rfl

#print axioms free_of_quiet
#print axioms period
end MonsterRoute.Canonical.Lifts
