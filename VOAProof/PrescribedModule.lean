import OrbitModule
import ReturnSupport
import OrbitTransport

/-! The constructed twisted module has exactly the prescribed
returns, including their individual scalars. The final theorem
allows a specified column space, grading and output map. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Channels
universe v u
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    (B : Axis A a R H) {g : Aut H} {N : ℕ}

theorem Axis.output (F : Orbit A a R) (i : G) (v : V) (k : ℤ) (x : (F.row i).carrier) :
    B.modes F N v k (RowSum.put F.row i x) 0 =
      (F.op (-i) i 0 (neg_add_cancel i)).val ((k:ℂ)/N) (B.split.get (-i) v) x := by
  nth_rw 1 [← B.split.total v]
  rw [map_sum,Finset.sum_apply,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single (-i)]
  · rw [modes,B.split.single F.op N (-i) i 0 (neg_add_cancel i),RowSum.same]
  · intro j _ ne
    rw [modes,B.split.single F.op N j i (j+i) rfl,RowSum.off]
    exact fun e => ne (eq_neg_of_add_eq_zero_left e.symm)
  · simp

namespace Returns
variable (T : Returns A) {b : HasInverse (T.obj 0)} (Q : T.Charges a R b)
    (c : C2Cofinite W) (pos : 0 < N) (align : B.Aligned (T.orbit a R b Q) g N)

def twisted : TwistedModule g N (RowSum.Space (T.row a R b)) := B.twisted _ c pos align

include c pos align in
theorem output (i : G) (v : V) (k : ℤ) (x : (T.row a R b i).carrier) :
    (T.twisted B Q c pos align).YM v k (RowSum.put (T.row a R b) i x) 0 =
      (T.prescribed a R b (-i) i (neg_add_cancel i)).val ((k:ℂ)/N) (B.split.get (-i) v) x := by
  have e := B.output (N:=N) (T.orbit a R b Q) i v k x
  rw [T.exact_op] at e
  exact e

variable {M Z : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup Z] [Module ℂ Z]

include c pos align in
theorem compatible
    (e : RowSum.Space (T.row a R b) ≃ₗ[ℂ] M) (grade : ℂ → Submodule ℂ M)
    (weight : ∀ t, (RowSum.weight (T.row a R b) t).map e.toLinearMap = grade t)
    (out : M →ₗ[ℂ] Z) (read : (T.row a R b 0).carrier →ₗ[ℂ] Z)
    (proj : ∀ y, out (e y) = read (y 0)) :
    ∃ U : TwistedModule g N M, U.weight = grade ∧
      ∀ i (x : (T.row a R b i).carrier) v k,
        out (U.YM v k (e (RowSum.put (T.row a R b) i x))) =
          read ((T.prescribed a R b (-i) i (neg_add_cancel i)).val ((k:ℂ)/N)
            (B.split.get (-i) v) x) := by
  let U := T.twisted B Q c pos align
  refine ⟨Channels.transport U e,funext weight,fun i x v k => ?_⟩
  rw [show (Channels.transport U e).YM = carry U e from rfl,carry_apply,proj]
  exact congrArg read (T.output B Q c pos align i v k x)

#print axioms twisted
#print axioms compatible
end Returns
end MonsterRoute.OppositeTensor.Phases
