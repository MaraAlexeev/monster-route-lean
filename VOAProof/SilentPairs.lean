import ColumnHom
import VOA.Huang.Intertwining

/-! Vanishing of a whole intertwining series propagates separately
in each input. This works for arbitrary vectors, including sums of
different weights. -/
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


variable {C M : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    {R : VertexOperatorAlgebra C} {U : OrdVModule R B} {X : OrdVModule R M} {T : OrdVModule R A}

theorem silent_right (Z : IntertwiningOperator U X T) {y x}
    (no : ∀ q, Z.val q y x = 0) (u : C) (p : ℤ) (q : ℂ) :
    Z.val q y (mode (X.YM u) p x) = 0 := by
  obtain ⟨l,cut⟩ := U.truncation u y
  obtain ⟨K,endpt⟩ := X.truncation u x
  induction p using WellFounded.induction (measure fun p : ℤ => (K-p).toNat).wf generalizing q with
  | h p ih =>
    by_cases big : K ≤ p
    · rw [endpt p big,map_zero]
    have t := Z.property.jacobi u y x l p (q-l)
    rw [finsum_eq_single _ (0:ℤ),finsum_eq_zero_of_forall_eq_zero] at t
    · have ne : negOnePow l ≠ 0 := by unfold negOnePow; split <;> norm_num
      simpa [no,cbz_zero,show negOnePow 0 = 1 by simp [negOnePow],smul_eq_zero,ne] using t
    · intro j
      by_cases neg : j < 0
      · rw [cbz_apply_neg _ neg,zero_smul]
      rw [cut _ (by omega),map_zero,LinearMap.zero_apply,smul_zero]
    · intro j nj
      by_cases neg : j < 0
      · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
      rw [no,map_zero,ih (p+j) (by change (K-(p+j)).toNat < (K-p).toNat; omega),
        smul_zero,sub_self,smul_zero]

theorem silent_left (Z : IntertwiningOperator U X T) {y x}
    (no : ∀ q, Z.val q y x = 0) (u : C) (l : ℤ) (q : ℂ) :
    Z.val q (mode (U.YM u) l y) x = 0 := by
  have t := Z.property.jacobi u y x l 0 q
  rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_single _ (0:ℤ)] at t
  · simpa [cbz_zero] using t.symm
  · intro j nj
    rw [cbz_zero_left,ite_eq_right nj,zero_smul]
  · intro j
    rw [no,map_zero,silent_right Z no,smul_zero,sub_self,smul_zero]

/-- A single witness in the chosen rectangle suffices for all pairs
of nonzero vectors, including nonhomogeneous ones. -/
theorem whole_rectangle {e : ExtendsFixed g W} (pos : 0 < n)
    (row : Row s r) (j : Fin n) (sw : W.IsSimple) (per : z^n = 1) (nb : b ≠ 0)
    (fixedRange : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    {v w q} (bv : v ∈ part z b) (jw : w ∈ piece s r j) (live : Z.val q v w ≠ 0)
    {y x} (by' : y ∈ part z b) (jx : x ∈ piece s r j) (ny : y ≠ 0) (nx : x ≠ 0) :
    ∃ p, Z.val p y x ≠ 0 := by
  by_contra! no
  have off (p : ℂ) : Z.val p v x = 0 := by
    have all : part z b ≤ ((Z.val p).flip x).ker := by
      rw [← one_mul b]
      apply phase_span sw pos per one_ne_zero nb (one_pow n) by' ny
      intro u hu k
      obtain ⟨t,rfl⟩ := (fixedRange u).mp (fixed.mp hu)
      exact silent_left Z no t k p
    exact all bv
  have all : piece s r j ≤ (Z.val q v).ker := by
    apply row.generate j x jx nx
    intro u fu k
    let t : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g fu⟩
    have h := silent_right Z off t k q
    change Z.val q v (mode (restrictedY s t) k x) = 0 at h
    rw [restricted_mode] at h
    exact h
  exact live (all jw)

#print axioms silent_right
#print axioms silent_left
#print axioms whole_rectangle
end MonsterRoute.PowerSectors.Desc
end
