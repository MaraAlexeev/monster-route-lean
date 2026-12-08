import ColumnGrading

/-! Faithfulness on a single nonzero vector only needs the twisted
module identities. It does not require irreducibility. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


variable {M : Type} [AddCommGroup M] [Module ℂ M] (Y : TwistedModule g n M)

theorem silent_iterate (pos : 0 < n) {x : M} {v : A}
    (zero : ∀ m, Y.YM v m x = 0) {l u} (hu : u ∈ g.twistedEigenspace n l)
    (p m : ℤ) : Y.YM (V.smul u p v) m x = 0 := by
  obtain ⟨b,hb⟩ := Y.truncation u x
  obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let k := ((b+l).toNat:ℤ)*n-l
  have ok : (k+l)%(n:ℤ) = 0 := by simp [k]
  have big : b ≤ k := by
    have h : ((b+l).toNat:ℤ) ≤ ((b+l).toNat:ℤ)*n :=
      le_mul_of_one_le_right (by omega) (by omega)
    unfold k
    omega
  induction p using WellFounded.induction (measure fun t : ℤ => (r-t).toNat).wf generalizing m with
  | h p ih =>
    by_cases high : r ≤ p
    · simp [hr p high]
    have eq := Y.jacobi l u hu v x p k (m-k) ok
    rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_single _ (0:ℕ)] at eq
    · simpa [cbinom_zero] using eq.symm
    · intro i ne
      rw [ih (p+i) (show (r-(p+i)).toNat < (r-p).toNat by omega),smul_zero]
    · intro i
      rcases lt_or_ge i 0 with neg|nonneg
      · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
      · rw [zero,hb _ (big.trans (le_add_of_nonneg_right (mul_nonneg nonneg (by omega)))),
          map_zero,map_zero,smul_zero,sub_zero,smul_zero]

theorem faithful_vector (pos : 0 < n) (per : g^n = 1) (sv : V.IsSimple)
    {x : M} (nx : x ≠ 0) {v : A} (nv : v ≠ 0) : ∃ m, Y.YM v m x ≠ 0 := by
  by_contra! zero
  let S : Submodule ℂ A :=
    { carrier := {u | ∀ m, Y.YM u m x = 0}
      zero_mem' := by intro m; simp
      add_mem' := by intro u w a b m; simp [a m,b m]
      smul_mem' := by intro c u a m; simp [a m] }
  have stable (u w : A) (p : ℤ) (hw : w ∈ S) : V.smul u p w ∈ S := by
    rw [← Fractional.resolution (g := g) pos u,VOA.LatGen.smul_sum_left]
    refine S.sum_mem fun i _ => ?_
    intro m
    apply silent_iterate Y pos hw (l := i)
    rw [← Fractional.phase_eq]
    have pr := Fractional.primitive pos
    exact avg_mem per (pow_ne_zero _ (pr.ne_zero pos.ne'))
      (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) _
  rcases sv.2 S stable with e|e
  · exact nv (show v ∈ (⊥ : Submodule ℂ A) from e ▸ (show v ∈ S from zero))
  · have h : V.vacuum ∈ S := by rw [e]; trivial
    exact nx (by simpa [Y.vacuum_YM] using (show Y.YM V.vacuum (-(n:ℤ)) x = 0 from h _))

#print axioms faithful_vector
end MonsterRoute.PowerSectors.Desc
end
