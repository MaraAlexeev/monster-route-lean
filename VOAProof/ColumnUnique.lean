import ChargeForced

/-! A compatible twisted action is unique on the entire column.
The comparison needs only its grading and the specified returns
from individual rows. No charge law for the proposed action is assumed. -/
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

namespace Column
variable {T} (C : T.Column j)

def Returns (Y : B →ₗ[ℂ] ℤ → End ℂ (T.space j)) (out : T.space j →ₗ[ℂ] A) : Prop :=
  ∀ k (x : T.cell j k) v q, out (Y v q (T.put j k x)) =
    singles (T.rows k).Z T.z (T.a^k.val) q v x.val

variable {M : TwistedModule (T.z^C.c) n (T.space j)} {out : T.space j →ₗ[ℂ] A}

theorem read_probe {Y : B →ₗ[ℂ] ℤ → End ℂ (T.space j)} (ret : Returns (T := T) Y out) (i : Fin n) (q : ℤ) (y : T.space j) :
    out (Y (C.probe i).u q y) =
      observe (T.rows i).Z (T.rows i).R j (C.probe i).u (y i) q := by
  conv_lhs => rw [← T.sum_put y,map_sum,map_sum]
  rw [sum_eq_single i]
  · rw [ret]
    simp only [singles,LinearMap.comp_apply,
      avg_self T.pos (inv_ne_zero (T.nz i)) (C.probe i).phase]
    rfl
  · intro k _ ne
    rw [ret]
    have diff : (T.a^i.val)⁻¹ ≠ (T.a^k.val)⁻¹ := fun h =>
      ne (Fin.ext (T.pr.pow_inj k.isLt i.isLt (inv_injective h).symm))
    have rt (r : Fin n) : ((T.a^r.val)⁻¹)^n = 1 := by rw [inv_pow,T.root_eq,inv_one]
    simp only [singles,LinearMap.comp_apply,
      avg_other (rt k) (inv_ne_zero (T.nz k)) (rt i) diff (C.probe i).phase,
      map_zero,LinearMap.zero_apply]
  · simp

theorem probe_result (ret : Returns (T := T) M.YM out) (i : Fin n) (q : ℤ) (y : T.space j) :
    out (M.YM (C.probe i).u q y) =
      observe (T.rows i).Z (T.rows i).R j (C.probe i).u (y i) q :=
  C.read_probe ret i q y

theorem arrow_forced (grade : M.weight = T.grade j) (ret : Returns (T := T) M.YM out)
    (i k : Fin n) (v : B) (q : ℤ) (x : T.cell j k) :
    C.arrow i k q v x = M.YM v q (T.put j k x) i := by
  refine T.by_cell k (fun y : T.cell j k => C.arrow i k q v y = M.YM v q (T.put j k y) i)
    ?_ (fun _ _ a b => by rw [map_add,map_add,map_add,Pi.add_apply,a,b]) x
  intro h y hy
  rw [C.unprojected]
  have below : ∀ t, M.weight t ≠ ⊥ → 0 ≤ t.re := by rw [grade]; exact T.nonnegative j
  exact (C.probe i).interior_forced (T.rows k).X C.c 0 _ T.period M below out
    (LinearMap.proj i) (fun t w hw => (show w ∈ T.grade j t by rwa [← grade]) i)
    (C.probe_result ret i) hy (by rw [grade]; exact T.put_grade k y hy)
    (fun w l => (ret k y w l).symm) v q

theorem forced (grade : M.weight = T.grade j) (ret : Returns (T := T) M.YM out) :
    C.field = M.YM := by
  apply LinearMap.ext
  intro v
  funext q
  apply LinearMap.ext
  intro x
  funext i
  rw [C.field_apply]
  conv_rhs => rw [← T.sum_put x,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun k _ => C.arrow_forced grade ret i k v q (x k)

theorem realization_iff (out : T.space j →ₗ[ℂ] A) :
    (∃ M : TwistedModule (T.z^C.c) n (T.space j),
      M.weight = T.grade j ∧ Returns (T := T) M.YM out) ↔
    C.JointJacobi ∧ Returns (T := T) C.field out := by
  constructor
  · rintro ⟨M,gr,ret⟩
    have eq := C.forced gr ret
    unfold JointJacobi
    rw [eq]
    exact ⟨M.jacobi,ret⟩
  · rintro ⟨jac,ret⟩
    exact ⟨C.asTwist jac,rfl,ret⟩

#print axioms forced
#print axioms realization_iff
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
