import FirstResidue

/-! Pick both pole orders simultaneously. The possible iterates
u_(l+t) v form a finite list together with zero. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}


theorem deep (H : Reads n g Y f) (u v : A) (l k m : ℤ) :
    ∃ a b : ℤ, Cold Y f u ((a+l)*n+k) ∧ Cold Y f v ((b+l)*n+m) ∧
      ∀ t : ℕ, Cold Y f (V.smul u (l+t) v) ((a+b)*n+(k+m)) := by
  obtain ⟨s,hs⟩ := H.low u
  obtain ⟨t,ht⟩ := H.low v
  obtain ⟨d,hd⟩ := high V u v l
  obtain ⟨r,hr⟩ := uniform (d := d) (P := fun i q => ∀ x, f (Y (V.smul u (l+i) v) (-q) x) = 0)
    (fun i => by
      obtain ⟨z,hz⟩ := H.low (V.smul u (l+i) v)
      exact ⟨1-z,fun q h => hz _ (by omega)⟩)
  let b := max 0 (max (l*n+k-s+1) (max (l*n+m-t+1) (k+m+r)))
  have le : b ≤ b*n := le_mul_of_one_le_right (by unfold b;omega) (by have := NeZero.pos n;omega)
  refine ⟨-b,-b,?_,?_,?_⟩
  · intro q h
    apply hs
    rw [add_mul,neg_mul] at h
    unfold b at *
    omega
  · intro q h
    apply ht
    rw [add_mul,neg_mul] at h
    unfold b at *
    omega
  intro i q h x
  by_cases e : i < d
  · have z : r ≤ -q := by
      rw [add_mul,neg_mul] at h
      unfold b at *
      omega
    simpa only [neg_neg] using hr i e (-q) z x
  simp [hd i (by omega)]

#print axioms deep
end MonsterRoute.Fractional.Residue
end
