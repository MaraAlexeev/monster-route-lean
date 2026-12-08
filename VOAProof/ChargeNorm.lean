import Sugawara24

/-! The current pairing gives a quadratic form on charges. Its value
on any simultaneous highest-weight vector is twice the grade. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

private theorem ground_action (u v : V.grading 1) (x : A)
    (kill : ∀ (w : V.grading 1) (n : ℤ), 0 < n → V.smul w n x = 0) :
    V.smul (V.smul u (-1) v) 1 x = V.smul v 0 (V.smul u 0 x) := by
  let N := adjointModule V
  have m : V.smul u (-1) v ∈ V.grading 2 := by simpa only [show (1:ℤ)+1-(-1)-1 = 2 by decide] using V.smul_mem_grading u.property v.property (-1)
  have t := oMod_smul_neg_one_eq_finsum_pairOp N u.property v.property x
  rw [oMod_homogeneous N m,finsum_eq_single _ 0] at t
  · exact t
  intro p ne
  unfold pairOp
  split
  · change V.smul u p (V.smul v (1+1-p-2) x) = 0
    rw [kill v _ (by omega),PreVertexAlgebra.smul_zero_right]
  · change V.smul v (1+1-p-2) (V.smul u p x) = 0
    rw [kill u _ (by omega),PreVertexAlgebra.smul_zero_right]

variable {V} (F : Frame V)

/-- Quadratic form dual to the current pairing. -/
def Frame.normSq (χ : Dual ℂ (V.grading 1)) : ℂ := ∑ i, χ (F.b i) * χ (F.d i)

theorem Frame.norm_of_ground (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) {n : ℤ} {x : A} (hx : x ∈ V.grading n) (nz : x ≠ 0)
    (kill : ∀ (u : V.grading 1) (m : ℤ), 0 < m → V.smul u m x = 0)
    (χ : Dual ℂ (V.grading 1)) (eig : ∀ u : V.grading 1, V.smul u 0 x = χ u • x) :
    F.normSq χ = 2 * n := by
  let f : A →ₗ[ℂ] A :=
    { toFun := fun y => V.smul y 1 x
      map_add' := fun _ _ => V.smul_add_left _ _ _ _
      map_smul' := fun _ _ => V.smul_smul_left _ _ _ _ }
  have e := congrArg f (F.sugawara sr hol c)
  rw [Frame.casimir,map_sum,map_smul] at e
  have w : f V.conformalVector = (n:ℂ) • x := V.L_zero_grading _ hx
  have term (i) : f (V.smul (F.b i) (-1) (F.d i)) = (χ (F.b i) * χ (F.d i)) • x := by
    change V.smul _ 1 x = _
    rw [ground_action V _ _ x kill,eig,PreVertexAlgebra.smul_smul_right,eig,smul_smul]
  simp only [term,w,smul_smul,← Finset.sum_smul] at e
  exact smul_left_injective ℂ nz e

theorem Frame.charge_norm_four (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) {χ} (h : χ ∈ charges V) : F.normSq χ = 4 := by
  obtain ⟨_,x,k,nz,e⟩ := h
  have t := F.norm_of_ground sr hol c x.property (fun z => nz (Subtype.ext z)) k χ e
  norm_num at t
  exact t

#print axioms Frame.norm_of_ground
#print axioms Frame.charge_norm_four
end MonsterRoute.Canonical
