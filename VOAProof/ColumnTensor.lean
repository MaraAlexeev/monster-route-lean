import MovingMiddle
import PrescribedModule

/-! Optional adapter to the realized columns on main. Supply
only the old cell models and the ordinary return comparison.
All interior maps are constructed by tensor cancellation. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid.Column
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical OppositeTensor
open Fractional.Recovery
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B D : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {U : VertexOperatorAlgebra D}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n} (K : T.Column j)
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {P : Phases C (Fin n)} {p : P.Onto} {R : Realization U C}
    (L : Phases.Axis P p R W)
    (S : Phases.Returns P) {b : HasInverse (S.obj 0)} (Q : S.Charges p R b)

theorem moving_of_tensor (sv : V.IsSimple) (c : C2Cofinite U)
    (align : L.Aligned (S.orbit p R b Q) (T.z^K.c) n)
    (E : ∀ i, (S.row p R b i).carrier ≃ₗ[ℂ] T.cell j i)
    (weight : ∀ i t x, x ∈ (S.row p R b i).isMod.weight t ↔
      (E i x).val ∈ (T.rows i).X.twist.weight t)
    (read : ∀ i x v (k : ℤ),
      T.output j (E 0 ((S.prescribed p R b (-i) i (neg_add_cancel i)).val ((k:ℂ)/n)
        (L.split.get (-i) v) x)) =
        singles (T.rows i).Z T.z (T.a^i.val) k v (E i x).val) : K.MovingPairs := by
  let d := LinearEquiv.piCongrRight E
  have grade (t) : (RowSum.weight (S.row p R b) t).map d.toLinearMap = T.grade j t := by
    ext y
    obtain ⟨x,rfl⟩ := d.surjective y
    constructor
    · rintro ⟨z,h,eq⟩
      have r : z = x := d.injective eq
      subst z
      exact fun i => (weight i t _).mp (h i)
    · exact fun h => ⟨x,fun i => (weight i t _).mpr (h i),rfl⟩
  obtain ⟨M,h,t⟩ := S.compatible L Q c T.pos align d _ grade (T.terminal j)
    ((T.output j).comp (E 0).toLinearMap) (fun _ => rfl)
  apply (K.compatible_moving sv).mp
  refine ⟨M,h,?_⟩
  intro i y v k
  obtain ⟨x,rfl⟩ := (E i).surjective y
  have put : d (RowSum.put (S.row p R b) i x) = T.put j i (E i x) := by
    funext l
    change E l (RowSum.put (S.row p R b) i x l) = (Pi.single (M:=fun r => ↥(T.cell j r)) i (E i x)) l
    by_cases eq : l=i
    · subst l
      rw [RowSum.same,Pi.single_eq_same]
    rw [RowSum.off _ eq,map_zero,Pi.single_eq_of_ne eq]
  rw [← put,t i x v k]
  exact read i x v k

#print axioms moving_of_tensor
end MonsterRoute.PowerSectors.Desc.ReturnGrid.Column
