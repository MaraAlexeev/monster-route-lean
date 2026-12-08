import InteriorBlock

/-! Assemble the finite calculations. The result is a bilinear
truncated field, even before testing compatibility between fields. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {j : Fin n} (D : Reader z b Z r j)

namespace Reader
variable {k : ℕ} (X : Sample (g^k) n)
    (c : ℕ) (low : ℝ) (R : Single B X.carrier A)

def interior (q : ℤ) : B →ₗ[ℂ] X.carrier →ₗ[ℂ] piece s r j :=
  assemble W.grading W.isInternal fun m =>
    (assemble X.twist.weight X.twist.isInternal fun h => (D.block c low R m h q).flip).flip

theorem on_weight {m h v x} (mv : v ∈ W.grading m) (hx : x ∈ X.twist.weight h) (q : ℤ) :
    D.interior X c low R q v x = D.block c low R m h q v x := by
  rw [interior,assemble_eq _ _ mv,LinearMap.flip_apply,assemble_eq _ _ hx,LinearMap.flip_apply]

theorem interior_grade {m h v x} (mv : v ∈ W.grading m) (hx : x ∈ X.twist.weight h) (q : ℤ) :
    (D.interior X c low R q v x).val ∈ s.twist.weight (h+m-q/n-1) := by
  rw [D.on_weight X c low R mv hx]
  exact D.block_grade c low R m h q v x

theorem interior_cut (v : B) (x : X.carrier) :
    ∃ K : ℤ, ∀ q ≥ K, D.interior X c low R q v x = 0 := by
  refine DoubleCover.by_grade W (fun u => ∃ K : ℤ, ∀ q ≥ K, D.interior X c low R q u x = 0)
    ?_ ?_ v
  · intro m u mu
    have all : x ∈ ⨆ h, X.twist.weight h := by
      rw [X.twist.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction X.twist.weight
      (motive := fun w => ∃ K : ℤ, ∀ q ≥ K, D.interior X c low R q u w = 0)
      all ?_ ⟨0,by simp⟩ ?_
    · intro h w hw
      refine ⟨bound n s.w.re h m,fun q hq => Subtype.ext ?_⟩
      change (D.interior X c low R q u w).val = 0
      by_contra ne
      have wt := D.interior_grade X c low R mu hw q
      have a := s.low _ (fun e => ne (e.le wt))
      have nn : (0:ℝ) < n := by exact_mod_cast pos
      have b : (n:ℝ)*(h.re+m-s.w.re) ≤ q := Int.ceil_le.mp hq
      have t : h.re+m-s.w.re ≤ (q:ℝ)/n := (le_div_iff₀ nn).mpr (by rwa [mul_comm])
      simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.intCast_re,
        ← Complex.ofReal_natCast,Complex.div_ofReal_re] at a
      linarith
    · rintro _ _ ⟨a,u⟩ ⟨b,v⟩
      exact ⟨max a b,fun q hq => by rw [map_add,u q (by omega),v q (by omega),add_zero]⟩
  · rintro _ _ ⟨a,u⟩ ⟨b,v⟩
    exact ⟨max a b,fun q hq =>
      by rw [map_add,LinearMap.add_apply,u q (by omega),v q (by omega),add_zero]⟩

/-- The source may itself be a nonzero row. No mode with two
nonzero row indices is used to define the candidate. -/
theorem interior_forced {M : Type} [AddCommGroup M] [Module ℂ M]
    (pz : z^n = 1) (T : TwistedModule (z^c) n M)
    (below : ∀ t, T.weight t ≠ ⊥ → low ≤ t.re)
    (out : M →ₗ[ℂ] A) (take : M →ₗ[ℂ] piece s r j)
    (grade : ∀ t y, y ∈ T.weight t → (take y).val ∈ s.twist.weight t)
    (probe : ∀ l y, out (T.YM D.u l y) = observe Z r j D.u (take y) l)
    {h x y} (hx : x ∈ X.twist.weight h) (hy : y ∈ T.weight h)
    (ret : ∀ w l, R l w x = out (T.YM w l y)) (v : B) (q : ℤ) :
    D.interior X c low R q v x = take (T.YM v q y) := by
  refine DoubleCover.by_grade W
    (fun u => D.interior X c low R q u x = take (T.YM u q y)) ?_ ?_ v
  · intro m u mu
    rw [D.on_weight X c low R mu hx]
    exact D.block_forced c pz T low below out take grade probe R x hy ret mu q
  · intro u w a b
    rw [map_add,LinearMap.add_apply,map_add,Pi.add_apply,LinearMap.add_apply,map_add,a,b]

end Reader

/-- Use a checked return as the single-mode input to the calculation. -/
def singles {k : ℕ} {X : Sample (g^k) n}
    (Y : IntertwiningOperator (along e) (fixedRow X pos) (fixedSource g)) (z : Aut W)
    (a : ℂ) : Single B X.carrier A :=
  fun q => (Y.val ((q:ℂ)/n)).comp (avg z n a⁻¹)

#print axioms Reader.interior_grade
#print axioms Reader.interior_cut
#print axioms Reader.interior_forced
end MonsterRoute.PowerSectors.Desc
end
