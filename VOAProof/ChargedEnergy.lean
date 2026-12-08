import ChargeSymmetry

/-! Compute the ambient weight directly, without assuming that the
charged highest vector is homogeneous for the ambient stress tensor. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

variable {C : Type} [AddCommGroup C] [Module ℂ C] {R : VertexOperatorAlgebra C}
  {h k : W.grading 1}

private theorem square (u : W.grading 1) (x : A) (z : ℂ)
    (peak : ∀ i : ℤ, 0 ≤ i → W.smul u i x = (if i = 0 then z else 0) • x) :
    W.smul (W.smul u (-1) u) 1 x = z^2 • x := by
  have kill (i : ℤ) (hi : 0 < i) : W.smul u i x = 0 := by
    simp [peak i hi.le,hi.ne']
  let N := adjointModule W
  have m : W.smul u (-1) u ∈ W.grading 2 := by
    simpa only [show (1:ℤ)+1-(-1)-1 = 2 by decide] using W.smul_mem_grading u.property u.property (-1)
  have t := oMod_smul_neg_one_eq_finsum_pairOp N u.property u.property x
  rw [oMod_homogeneous N m,finsum_eq_single _ 0] at t
  · have eq : W.smul (W.smul u (-1) u) 1 x = W.smul u 0 (W.smul u 0 x) := t
    rw [eq,peak 0 le_rfl,ite_eq_left rfl,W.smul_smul_right,peak 0 le_rfl,ite_eq_left rfl,smul_smul,sq]
  intro p ne
  unfold pairOp
  split
  · change W.smul u p (W.smul u (1+1-p-2) x) = 0
    rw [kill _ (by omega),W.smul_zero_right]
  · change W.smul u (1+1-p-2) (W.smul u p x) = 0
    rw [kill _ (by omega),W.smul_zero_right]

theorem Core.energy (D : Core h k R) {a b p q d : ℂ} {x : A}
    (stress : D.put R.conformalVector = W.conformalVector -
      a • W.smul h (-1) h - b • W.smul k (-1) k)
    (peak : HighestAt h k p q x)
    (low : W.smul (D.put R.conformalVector) 1 x = d • x) :
    W.smul W.conformalVector 1 x = (d + a*p^2 + b*q^2) • x := by
  have eq : W.conformalVector = D.put R.conformalVector +
      a • W.smul h (-1) h + b • W.smul k (-1) k := by rw [stress]; abel
  rw [eq,W.smul_add_left,W.smul_add_left,low,W.smul_smul_left,W.smul_smul_left,
    square h x p (fun i hi => (peak i hi).1),square k x q (fun i hi => (peak i hi).2),
    smul_smul,smul_smul,add_smul,add_smul]

theorem Core.fricke_current (D : Core h k R) {n : ℕ} (pos : 0 < n) {b : ℂ}
    (stress : D.put R.conformalVector = W.conformalVector -
      (1/(4*(n:ℂ))) • W.smul h (-1) h - b • W.smul k (-1) k)
    {x : A} (nz : x ≠ 0) (peak : HighestAt h k 2 0 x)
    (low : W.smul (D.put R.conformalVector) 1 x = (1-1/(n:ℂ)) • x) :
    ∃ e : W.grading 1, e.val = x ∧ e ≠ 0 ∧ ⁅h,e⁆ = (2:ℂ) • e ∧ ⁅k,e⁆ = 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have m : x ∈ W.grading 1 := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,Int.cast_one]
    change W.smul W.conformalVector 1 x = _
    rw [D.energy stress peak low]
    congr 1
    field_simp
    ring
  refine ⟨⟨x,m⟩,rfl,fun t => nz (congrArg Subtype.val t),Subtype.ext ?_,Subtype.ext ?_⟩
  · exact (show W.smul h 0 x = (2:ℂ) • x by simpa using (peak 0 le_rfl).1)
  · exact (show W.smul k 0 x = 0 by simpa using (peak 0 le_rfl).2)

#print axioms Core.energy
#print axioms Core.fricke_current
end MonsterRoute.Reflection
