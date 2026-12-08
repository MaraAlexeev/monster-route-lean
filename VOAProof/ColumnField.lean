import ColumnArrows

/-! A field on the finite product of the cells in one column. -/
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
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

def grade (j : Fin n) (h : ℂ) : Submodule ℂ (T.space j) where
  carrier := {x | ∀ i, (x i).val ∈ (T.rows i).X.twist.weight h}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun ha hb i => Submodule.add_mem _ (ha i) (hb i)
  smul_mem' := fun c _ ha i => Submodule.smul_mem _ c (ha i)

namespace Column
variable {T} (C : T.Column j)

def field : B →ₗ[ℂ] ℤ → End ℂ (T.space j) :=
  LinearMap.pi fun q => LinearMap.mk₂ ℂ
    (fun (v : B) (x : T.space j) i => ∑ k, C.arrow i k q v (x k))
    (by intros; funext i; simp [sum_add_distrib])
    (by intros; funext i; simp [Finset.smul_sum])
    (by intros; funext i; simp [sum_add_distrib])
    (by intros; funext i; simp [Finset.smul_sum])

theorem field_apply (v : B) (q : ℤ) (x : T.space j) (i : Fin n) :
    C.field v q x i = ∑ k, C.arrow i k q v (x k) := rfl

theorem support (l : ℕ) (v : B) (hv : v ∈ (T.z^C.c).twistedEigenspace n l)
    (q : ℤ) (off : (q+l)%n ≠ 0) : C.field v q = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [C.field_apply]
  exact sum_eq_zero fun k _ => by rw [C.arrow_support i k hv q off,LinearMap.zero_apply]

theorem truncation (v : B) (x : T.space j) :
    ∃ K : ℤ, ∀ q ≥ K, C.field v q x = 0 := by
  have h (p : Fin n × Fin n) := C.arrow_cut p.1 p.2 v (x p.2)
  choose f hf using h
  refine ⟨univ.sup' ⟨(j,j),mem_univ _⟩ f,fun q hq => ?_⟩
  funext i
  rw [C.field_apply]
  exact sum_eq_zero fun k _ => hf (i,k) q ((le_sup' f (mem_univ (i,k))).trans hq)

theorem fixed_field (u : (orbifold (Subgroup.zpowers g)).carrier)
    (q : ℤ) (x : T.space j) (i : Fin n) :
    (C.field (e.f u) q x i).val = (T.rows i).X.twist.YM u.val q (x i).val := by
  rw [C.field_apply,sum_eq_single i]
  · exact C.fixed_diag i u q _
  · intro k _ ne
    rw [C.fixed_off (Ne.symm ne),LinearMap.zero_apply]
  · simp

theorem vacuum (q : ℤ) : C.field W.vacuum q = if q = -(n:ℤ) then 1 else 0 := by
  apply LinearMap.ext
  intro x
  funext i
  apply Subtype.ext
  rw [← e.hom.map_vacuum,C.fixed_field]
  change (T.rows i).X.twist.YM V.vacuum q (x i).val = _
  rw [(T.rows i).X.twist.vacuum_YM]
  split <;> rfl

theorem energy (h : ℂ) (x : T.space j) (hx : x ∈ T.grade j h) :
    C.field W.conformalVector n x = h • x := by
  funext i
  apply Subtype.ext
  rw [← e.conformal,C.fixed_field]
  exact (T.rows i).X.twist.L0_weight _ _ (hx i)

theorem shift {m h v x} (mv : v ∈ W.grading m) (hx : x ∈ T.grade j h) (q : ℤ) :
    C.field v q x ∈ T.grade j (h+m-q/n-1) := by
  intro i
  rw [C.field_apply,Submodule.coe_sum]
  exact Submodule.sum_mem _ fun k _ => C.arrow_weight i k mv (hx k) q

#print axioms energy
#print axioms shift
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
