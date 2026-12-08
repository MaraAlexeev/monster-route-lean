import CommonDenominator

/-! Construct a solution with convergent values on every state.
A formal twist ensures consistency and linearity. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

open Offset PowerSeries
variable (s : Sample g N)

theorem formal_ward (per : g^N = 1) : wardAt g N (disk N).val (Z s) :=
  solution s per

theorem scalar_solution (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V)
    (hol : Holomorphic V) (s : Sample g N) :
    ∃ H : A →ₗ[ℂ] disk N, H V.vacuum ≠ 0 ∧ wardAt g N (AlgHom.id ℂ (disk N)) H ∧
      ∀ u, controls g (H V.vacuum) u (H u) := by
  obtain ⟨d,dn,h⟩ := common pos per sr hol
  have ex (u : A) : ∃ c, controls g d u c := (show u ∈ controlled g d by rw [h]; trivial)
  choose c hc using ex
  have nz : Z s V.vacuum ≠ 0 := fun e => vacuum_unit s (by rw [e,map_zero])
  have eq (u) : (c u).val * Z s V.vacuum = d.val * Z s u :=
    (hc u _ _ _ (formal_ward s per)).symm
  have inj {a b : disk N} (e : a.val * Z s V.vacuum = b.val * Z s V.vacuum) : a = b :=
    Subtype.ext (mul_right_cancel₀ nz e)
  have val : c V.vacuum = d := inj (eq _)
  let H : A →ₗ[ℂ] disk N :=
    { toFun := c
      map_add' := by
        intro u v
        apply inj
        change _ = ((c u).val + (c v).val) * _
        rw [add_mul,eq,eq,eq,map_add,mul_add]
      map_smul' := by
        intro a u
        apply inj
        change _ = (a • (c u).val) * _
        rw [eq,smul_mul_assoc,eq,map_smul,mul_smul_comm] }
  refine ⟨H,show c V.vacuum ≠ 0 by rwa [val],?_,?_⟩
  · intro D p q hp hq le u hu v hv j phase r hr
    have kill (b : disk N) (zero : (disk N).val b * Z s V.vacuum = 0) : b = 0 :=
      inj (zero.trans (show (0 : Series) * Z s V.vacuum = 0 from zero_mul _).symm)
    apply kill
    have t (x) : (disk N).val (H x) * Z s V.vacuum = d.val * Z s x := eq x
    have step (a : disk N) (x : A) :
        (disk N).val a * (disk N).val (H x) * Z s V.vacuum =
          d.val * ((disk N).val a * Z s x) := by
      rw [mul_assoc,t,mul_left_comm]
    simp only [map_add,map_sum,AlgHom.id_apply,map_mul,add_mul,sum_mul,t,step]
    have a := congrArg (fun z => d.val * z)
      (formal_ward s per D p q hp hq le u hu v hv j phase r hr)
    simpa only [mul_add,mul_sum,mul_zero] using a
  · intro u
    change controls g (c V.vacuum) u (c u)
    rw [val]
    exact hc u

#print axioms scalar_solution
end MonsterRoute.Heat
