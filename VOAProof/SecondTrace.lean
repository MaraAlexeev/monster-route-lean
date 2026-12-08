import Killing24

/-! The same primary trace, one grade higher, detects the current pairing
even in the exceptional case where the Killing form vanishes. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def currentRep (n : ℤ) : V.grading 1 →ₗ⁅ℂ⁆ End ℂ (V.grading n) where
  toFun u := onGrade V u n
  map_add' u v := LinearMap.ext fun x => Subtype.ext (V.smul_add_left u v 0 x)
  map_smul' a u := LinearMap.ext fun x => Subtype.ext (V.smul_smul_left a u 0 x)
  map_lie' {u v} := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.smul (V.smul u 0 v) 0 x =
      V.smul u 0 (V.smul v 0 x) - V.smul v 0 (V.smul u 0 x)
    rw [V.zeroMode_isDerivation]

def between (u : V.grading 1) (a b : ℤ) : V.grading a →ₗ[ℂ] V.grading b :=
  ((mode (V.Y u) (a-b)).comp (V.grading a).subtype).codRestrict (V.grading b) fun x => by
    have t := V.smul_mem_grading u.property x.property (a-b)
    rw [show 1+a-(a-b)-1=b by omega] at t
    exact t

private theorem swap (u : V.grading 1) (a : ℂ) (ha : V.smul u 1 u = a • V.vacuum)
    (m : ℤ) (x : A) :
    V.smul u m (V.smul u (-m) x) - V.smul u (-m) (V.smul u m x) =
      ((m:ℂ) * a) • x := by
  have t := VHat.mode_commutator_vec V u u x m (-m)
  rw [finsum_eq_single _ 1 (by
    intro i ne
    rcases lt_or_ge i 0 with neg | pos
    · rw [cbz_apply_neg _ neg,zero_smul]
    have z : V.smul u i u = 0 := by
      by_cases e : i = 0
      · subst i; exact congrArg Subtype.val (lie_self u)
      have g := V.smul_mem_grading u.property u.property i
      rwa [V.positivity _ (by omega),Submodule.mem_bot] at g
    rw [z,PreVertexAlgebra.smul_zero_left,smul_zero])] at t
  rw [t,ha,show m + -m - 1 = -1 by omega,PreVertexAlgebra.smul_smul_left,
    PreVertexAlgebra.smul_vacuum_left,ite_eq_left rfl,smul_smul,
    cbz_apply_nonneg _ zero_le_one]
  simp [gBinom]

private theorem return_traces (sr : StronglyRational V) (u : V.grading 1)
    (p : LinearMap.BilinForm ℂ (V.grading 1))
    (pair : ∀ u x : V.grading 1, V.smul u 1 x = p u x • V.vacuum) :
    LinearMap.trace ℂ _ ((between V u 1 2).comp (between V u 2 1)) =
      p u u * (1 + (finrank ℂ (V.grading 1) : ℂ)) ∧
    LinearMap.trace ℂ _ ((between V u 0 2).comp (between V u 2 0)) = 2 * p u u := by
  have := V.finrank 0
  have := V.finrank 1
  have := V.finrank 2
  constructor
  · have e : (between V u 2 1).comp (between V u 1 2) =
        (p u).smulRight u + p u u • 1 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change V.smul u 1 (V.smul u (-1) x) = p u x • u.val + p u u • x.val
      have t := swap V u _ (pair u u) 1 x
      rw [pair,PreVertexAlgebra.smul_smul_right,PreVertexAlgebra.smul_vacuum_neg_one,
        Int.cast_one,one_mul] at t
      exact (sub_eq_iff_eq_add.mp t).trans (add_comm _ _)
    rw [LinearMap.trace_comp_comm',e,map_add,map_smul,LinearMap.trace_smulRight,
      LinearMap.trace_one,smul_eq_mul,mul_add,mul_one]
  · have e : (between V u 2 0).comp (between V u 0 2) = (2 * p u u) • 1 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change V.smul u 2 (V.smul u (-2) x) = (2 * p u u) • x.val
      have z := V.smul_mem_grading u.property x.property 2
      rw [V.positivity _ (by decide),Submodule.mem_bot] at z
      have t := swap V u _ (pair u u) 2 x
      simpa only [z,PreVertexAlgebra.smul_zero_right,sub_zero,Int.cast_ofNat] using t
    rw [LinearMap.trace_comp_comm',e,map_smul,LinearMap.trace_one,
      sr.toStronglyFinite.finrank_grading_zero_eq_one,Nat.cast_one,smul_eq_mul,mul_one]

private theorem square_two (u : V.grading 1) (x : V.grading 2) :
    V.smul (V.smul u (-1) u) 1 x =
      V.smul u (-2) (V.smul u 2 x) + (V.smul u (-1) (V.smul u 1 x) +
      (V.smul u 0 (V.smul u 0 x) + (V.smul u (-1) (V.smul u 1 x) +
      V.smul u (-2) (V.smul u 2 x)))) := by
  let N := adjointModule V
  have m := V.smul_mem_grading u.property u.property (-1)
  rw [show (1:ℤ)+1-(-1)-1 = 2 by decide] at m
  have t := oMod_smul_neg_one_eq_finsum_pairOp N u.property u.property x
  rw [oMod_homogeneous N m] at t
  have high (i : ℤ) (h : 3 ≤ i) : V.smul u i x = 0 := by
    have g := V.smul_mem_grading u.property x.property i
    rwa [V.positivity _ (by omega),Submodule.mem_bot] at g
  have supp : Function.support (fun p => pairOp N u u 1 1 p x) ⊆
      (({-2,-1,0,1,2} : Finset ℤ) : Set ℤ) := by
    intro p hp
    by_contra ne
    simp at ne
    apply hp
    dsimp only
    unfold pairOp
    split
    · change V.smul u p (V.smul u (1+1-p-2) x) = 0
      rw [high _ (by omega),PreVertexAlgebra.smul_zero_right]
    · change V.smul u (1+1-p-2) (V.smul u p x) = 0
      rw [high _ (by omega),PreVertexAlgebra.smul_zero_right]
  rw [finsum_eq_sum_of_support_subset _ supp,Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_pair (by decide)] at t
  exact t

theorem second_diagonal (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (dim : finrank ℂ (V.grading 1) = 24)
    (p : LinearMap.BilinForm ℂ (V.grading 1))
    (pair : ∀ u x : V.grading 1, V.smul u 1 x = p u x • V.vacuum) (u : V.grading 1) :
    LinearMap.trace ℂ _ ((currentRep V 2 u).comp (currentRep V 2 u)) = 32760 * p u u := by
  have := V.finrank 2
  let R := (between V u 1 2).comp (between V u 2 1)
  let S := (between V u 0 2).comp (between V u 2 0)
  let D := currentRep V 2 u
  let b : End ℂ (V.grading 2) := S + (R + (D.comp D + (R + S))) - (p u u / 12) • ((2:ℂ) • 1)
  have act (x : V.grading 2) : (b x).val = V.smul (quadratic V u (p u u)) 1 x := by
    have w : V.smul V.conformalVector 1 x = (2:ℂ) • x.val := by
      have t := V.L_zero_grading _ x.property
      rw [Int.cast_ofNat] at t
      exact t
    rw [quadratic,sub_eq_add_neg,← neg_smul,PreVertexAlgebra.smul_add_left,
      PreVertexAlgebra.smul_smul_left,w,square_two,neg_smul]
    rw [← sub_eq_add_neg]
    rfl
  have t := primary_trace_at V sr hol charge (quadratic_mem V u (p u u))
    (quadratic_primary V sr charge u _ (pair u u)) 1 b act
  obtain ⟨r,s⟩ := return_traces V sr u p pair
  change LinearMap.trace ℂ (V.grading 2) b = 0 at t
  unfold b R S D at t
  simp only [map_sub,map_add,map_smul,r,s,LinearMap.trace_one,smul_eq_mul,dim,
    all_weight_two V sr hol charge] at t
  push_cast at t
  linear_combination t

#print axioms second_diagonal
end MonsterRoute.Canonical
