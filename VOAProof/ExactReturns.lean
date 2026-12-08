import ReturnReading
import ColumnUnique

/-! The assembled fields have exactly the prescribed single returns,
even before imposing the remaining joint Jacobi equations. -/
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

def terminal (j : Fin n) : T.space j →ₗ[ℂ] A := (T.output j).comp (LinearMap.proj T.baseIndex)

namespace Column
variable {T} (C : T.Column j)

theorem homogeneous_return (sv : V.IsSimple) (k : Fin n) {m h v}
    (mv : v ∈ W.grading m) (bv : v ∈ part T.z (T.a^k.val)⁻¹)
    (x : T.cell j k) (hx : x.val ∈ (T.rows k).X.twist.weight h) (q : ℤ) :
    T.output j (C.arrow T.baseIndex k q v x) = (T.rows k).Z.val ((q:ℂ)/n) v x.val := by
  obtain ⟨y,hy,eq⟩ := T.lift_return sv k mv bv x hx q
  rw [← eq,C.unprojected,(C.probe T.baseIndex).on_weight _ _ _ _ mv hx]
  let t := h+m-q/n-1
  let E := (C.probe T.baseIndex).window t
  let w : sliceAt (T.rows T.baseIndex).X (T.rows T.baseIndex).R j t := ⟨y,hy⟩
  have val : E.decode (fun a => bounded W n ((C.probe T.baseIndex).index*C.c)
      (singles (T.rows k).Z T.z (T.a^k.val)) (C.probe T.baseIndex).u ((C.probe T.baseIndex).degree+m)
      (Recovery.bound n 0 h (C.probe T.baseIndex).degree) (Recovery.bound n 0 h m) a.val q v x.val) = w := by
    refine Eq.trans ?_ (E.left w)
    apply congrArg E.decode
    funext l
    exact C.return_test k mv bv x hx q y eq l.val
  exact congrArg (fun z : sliceAt (T.rows T.baseIndex).X (T.rows T.baseIndex).R j t => T.output j z.val) val

theorem arrow_return (sv : V.IsSimple) (k : Fin n) (x : T.cell j k) (v : B) (q : ℤ) :
    T.output j (C.arrow T.baseIndex k q v x) =
      singles (T.rows k).Z T.z (T.a^k.val) q v x.val := by
  let b := (T.a^k.val)⁻¹
  have nz := inv_ne_zero (T.nz k)
  have rt : b^n = 1 := by unfold b; rw [inv_pow,T.root_eq,inv_one]
  have charge : T.a^T.baseIndex.val/T.a^k.val = b := by
    change T.a^0/T.a^k.val = _
    rw [pow_zero,one_div]
  refine T.by_cell k (fun y : T.cell j k =>
    T.output j (C.arrow T.baseIndex k q v y) =
      singles (T.rows k).Z T.z (T.a^k.val) q v y.val) ?_
    (fun _ _ a d => by rw [map_add,map_add,Submodule.coe_add,map_add,a,d]) x
  intro h y hy
  refine DoubleCover.by_grade W (fun u => T.output j (C.arrow T.baseIndex k q u y) =
    singles (T.rows k).Z T.z (T.a^k.val) q u y.val) ?_
    (fun _ _ a d => by rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,a,d]) v
  intro m u mu
  have ph := avg_mem T.period nz rt u
  have same : C.arrow T.baseIndex k q (avg T.z n b u) = C.arrow T.baseIndex k q u := by
    unfold arrow Reader.charged
    rw [LinearMap.comp_apply,LinearMap.comp_apply,charge,avg_self T.pos nz ph]
  rw [← same]
  exact C.homogeneous_return sv k (avg_grade mu T.z n b) ph y hy q

theorem exact_returns (sv : V.IsSimple) : Returns (T := T) C.field (T.terminal j) := by
  intro k x v q
  change T.output j (C.field v q (T.put j k x) T.baseIndex) = _
  rw [C.field_apply,sum_eq_single k]
  · rw [put,LinearMap.single_apply,Pi.single_eq_same]
    exact C.arrow_return sv k x v q
  · intro i _ ne
    rw [put,LinearMap.single_apply,Pi.single_eq_of_ne ne,map_zero]
  · simp

theorem compatible_iff (sv : V.IsSimple) :
    (∃ M : TwistedModule (T.z^C.c) n (T.space j),
      M.weight = T.grade j ∧ Returns (T := T) M.YM (T.terminal j)) ↔ C.JointJacobi := by
  rw [C.realization_iff]
  exact and_iff_left (C.exact_returns sv)

#print axioms exact_returns
#print axioms compatible_iff
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
