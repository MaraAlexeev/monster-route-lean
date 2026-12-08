import ProjectedReturns

/-! The interior calculation reproduces the whole multiplication
of the destination on column zero, for every pair of nonzero rows.
In particular the finite test choices do not change this answer. -/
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


variable {e : ExtendsFixed g W} {pos : 0 < n} {per : g^n = 1}
    {data : ThreePoints F Q s r P z b}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    (law : RowProducts e z b F Q s r P pos per data Z)

variable {k : ℕ} {X : Sample (g^k) n} {S : End ℂ X.carrier} {J : B →ₗ[ℂ] X.carrier}
    {d : ℂ} {points : ThreePoints F Q X S J z d}
    {Y : IntertwiningOperator (along e) (fixedRow X pos) (fixedSource g)}
    (src : RowProducts e z d F Q X S J pos per points Y)
    (D : Reader z b Z r ⟨0,pos⟩)

include law src

theorem first_column (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (nd : d ≠ 0) (rd : d^n = 1) (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    {w} (dw : w ∈ part z d) (v : B) (q : ℤ) :
    (D.interior X 0 0 (singles Y z d) q v (J w)).val = P (padded W n v q w) := by
  obtain ⟨L,left⟩ := pull_exists e
  let out := L.comp (avg z n 1)
  let T := zeroTwist z pos
  have probe (l : ℤ) (y : B) :
      out (T.YM D.u l y) = observe Z r ⟨0,pos⟩ D.u (law.takeZero y) l := by
    have h := law.project_pair pz nb rb L left D.u y l (.inl D.phase)
    rw [avg_self pos (inv_ne_zero nb) D.phase] at h
    exact h.symm
  refine by_part pos pz nd rd
    (fun x => (D.interior X 0 0 (singles Y z d) q v (J x)).val = P (padded W n v q x))
    ?_ (fun _ _ a c => by rw [map_add,map_add,Submodule.coe_add,map_add,map_add,a,c]) dw
  intro m x mx dx
  have wt : x ∈ T.weight (m:ℂ) := by
    change x ∈ adjWeight W (m:ℂ)
    rwa [adjWeight_cast]
  have hx : J x ∈ X.twist.weight (m:ℂ) := src.take_grade pz nd rd fx _ _ wt
  have ret (u : B) (l : ℤ) : singles Y z d l u (J x) = out (T.YM u l x) :=
    src.project_pair pz nd rd L left u x l (.inr dx)
  exact congrArg (fun a : piece s r ⟨0,pos⟩ => a.val) (D.interior_forced X 0 0 (singles Y z d) pz T (zero_lower z pos)
    out law.takeZero (law.take_grade pz nb rb fx) probe hx wt ret v q)

theorem first_column_product (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (nd : d ≠ 0) (rd : d^n = 1) (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    {w} (dw : w ∈ part z d) (v : B) (m : ℤ) :
    (D.interior X 0 0 (singles Y z d) (m*n) v (J w)).val = P (W.smul v m w) := by
  rw [first_column law src D pz nb rb nd rd fx dw,padded_at pos]
  rfl

#print axioms first_column
#print axioms first_column_product
end MonsterRoute.PowerSectors.Desc
end
