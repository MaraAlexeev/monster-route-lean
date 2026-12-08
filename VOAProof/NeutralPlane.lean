import OppositePartner

/-! The neutral highest space determines the whole zero-charge current
algebra. The two quadratic terms in the stress tensor act by zero on
a neutral highest current, so its original weight would also be one. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

variable {C : Type} [AddCommGroup C] [Module ℂ C] {R : VertexOperatorAlgebra C}

def HighestAt (h k : W.grading 1) (a b : ℂ) (x : A) : Prop :=
  ∀ i : ℤ, 0 ≤ i →
    W.smul h i x = (if i = 0 then a else 0) • x ∧
    W.smul k i x = (if i = 0 then b else 0) • x

structure Core (h k : W.grading 1) (R : VertexOperatorAlgebra C) where
  put : C →ₗ[ℂ] A
  inj : Function.Injective put
  image : ∀ x, HighestAt h k 0 0 x ↔ x ∈ LinearMap.range put
  vacuum : put R.vacuum = W.vacuum
  product : ∀ u i v, put (R.smul u i v) = W.smul (put u) i (put v)
  stress : ∃ a b : ℂ, put R.conformalVector = W.conformalVector -
    a • W.smul h (-1) h - b • W.smul k (-1) k

variable {h k : W.grading 1}
private theorem no_square (u x : W.grading 1) (z : ∀ i : ℤ, 0 ≤ i → W.smul u i x = 0) :
    W.smul (W.smul u (-1) u) 1 x = 0 := by
  rw [square_action,z 1 (by decide),z 0 le_rfl,W.smul_zero_right,W.smul_zero_right,add_zero,add_zero]

theorem Core.no_current (D : Core h k R) (quiet : R.grading 1 = ⊥)
    (x : W.grading 1) (peak : HighestAt h k 0 0 x) : x = 0 := by
  obtain ⟨u,hu⟩ := (D.image _).mp peak
  have z (i : ℤ) (hi : 0 ≤ i) : W.smul h i x = 0 ∧ W.smul k i x = 0 := by
    simpa using peak i hi
  have m : u ∈ R.grading 1 := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,Int.cast_one,one_smul]
    change R.smul R.conformalVector 1 u = u
    apply D.inj
    obtain ⟨a,b,eq⟩ := D.stress
    have w : W.smul W.conformalVector 1 x = x := by
      have t := W.L_zero_grading _ x.property
      rw [Int.cast_one,one_smul] at t
      exact t
    rw [D.product,eq,hu,sub_eq_add_neg,sub_eq_add_neg,W.smul_add_left,W.smul_add_left,
      ← neg_smul,← neg_smul,W.smul_smul_left,W.smul_smul_left,
      no_square h x (fun i hi => (z i hi).1),no_square k x (fun i hi => (z i hi).2),
      smul_zero,smul_zero,add_zero,add_zero,w]
  rw [quiet,Submodule.mem_bot] at m
  rw [m,map_zero] at hu
  exact Subtype.ext hu.symm

private theorem highest_zero (x : W.grading 1) (a : ⁅h,x⁆ = 0) (b : ⁅k,x⁆ = 0)
    (c : W.smul h 1 x = 0) (d : W.smul k 1 x = 0) : HighestAt h k 0 0 x := by
  intro i hi
  simp only [ite_self,zero_smul]
  rcases eq_or_ne i 0 with rfl|ne
  · exact ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩
  rcases eq_or_ne i 1 with rfl|nt
  · exact ⟨c,d⟩
  have t (v : W.grading 1) := W.smul_mem_grading v.property x.property i
  simp only [W.positivity (1+1-i-1) (by omega),Submodule.mem_bot] at t
  exact ⟨t h,t k⟩


private theorem multiple (u x : W.grading 1) (nz : W.smul u 1 u ≠ 0) :
    ∃ a : ℂ, W.smul u 1 x = a • W.smul u 1 u := by
  have m (y : W.grading 1) : W.smul u 1 y ∈ W.grading 0 :=
    W.smul_mem_grading u.property y.property 1
  simp only [W.vacuum_grade,Submodule.mem_span_singleton] at m
  obtain ⟨a,ha⟩ := m x
  obtain ⟨b,hb⟩ := m u
  have ne : b ≠ 0 := by
    intro z
    exact nz (by rw [← hb,z,zero_smul])
  exact ⟨a/b,by rw [← ha,← hb,smul_smul,div_mul_cancel₀ _ ne]⟩

/-- Subtract the two components measured by second poles. The remainder
has no positive modes and hence vanishes in the neutral theory. -/
theorem Core.plane (D : Core h k R) (quiet : R.grading 1 = ⊥)
    (comm : ⁅h,k⁆ = 0) (cross : W.smul h 1 k = 0)
    (hh : W.smul h 1 h ≠ 0) (kk : W.smul k 1 k ≠ 0)
    (x : W.grading 1) (hx : ⁅h,x⁆ = 0) (kx : ⁅k,x⁆ = 0) :
    ∃ a b : ℂ, x = a • h + b • k := by
  obtain ⟨a,ha⟩ := multiple h x hh
  obtain ⟨b,hb⟩ := multiple k x kk
  have kh := (W.oneMode_symm_grading1 k.property h.property).trans cross
  let y := x - (a • h + b • k)
  refine ⟨a,b,sub_eq_zero.mp (D.no_current quiet y (highest_zero y ?_ ?_ ?_ ?_))⟩
  · simp [y,lie_sub,lie_add,lie_smul,hx,comm]
  · have t : ⁅k,h⁆ = 0 := by rw [← lie_skew,comm,neg_zero]
    simp [y,lie_sub,lie_add,lie_smul,kx,t]
  · change W.smul h 1 (x.val - (a • h.val + b • k.val)) = 0
    rw [sub_eq_add_neg,← neg_one_smul ℂ (a • h.val + b • k.val),
      W.smul_add_right,W.smul_smul_right,W.smul_add_right,W.smul_smul_right,W.smul_smul_right,
      cross,smul_zero,add_zero,neg_one_smul,ha,add_neg_cancel]
  · change W.smul k 1 (x.val - (a • h.val + b • k.val)) = 0
    rw [sub_eq_add_neg,← neg_one_smul ℂ (a • h.val + b • k.val),
      W.smul_add_right,W.smul_smul_right,W.smul_add_right,W.smul_smul_right,W.smul_smul_right,
      kh,smul_zero,zero_add,neg_one_smul,hb,add_neg_cancel]

#print axioms Core.no_current
#print axioms Core.plane
end MonsterRoute.Reflection
