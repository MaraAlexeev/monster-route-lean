import CubeInversion
import SourceTrace
import PrimeCopies

/-! Trace realizations for the two copies on a common subdivision grid. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Three MonsterRoute.Torsion
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {U X Y E : Obj}
  {L : Label p → LWModule U.V}

def horizIndex : ZMod p ≃ H p p where
  toFun j := ⟨(0,j),source.mpr rfl⟩
  invFun i := i.val.2
  left_inv _ := rfl
  right_inv i := Subtype.ext (Prod.ext (source.mp i.property).symm rfl)


def vertIndex : ZMod p ≃ H p 1 where
  toFun j := ⟨(j,0),target.mpr rfl⟩
  invFun i := i.val.1
  left_inv _ := rfl
  right_inv i := Subtype.ext (Prod.ext rfl (target.mp i.property).symm)

def Copy.asSum {S : AddSubgroup (Label p)} (A : Copy U X L S) (index : ZMod p ≃ S) :
    SourceSum A.j (fun j => L (index j).val) where
  put j := A.put (index j)
  get j := A.get (index j)
  same j := A.left (index j)
  total x := by
    have h := index.sum_comp (fun i => A.put i (A.get i x))
    exact h.trans (by simp only [A.right,A.gr.total])
  act j := A.act (index j)
  up := by
    intro j w x hx
    apply eigenvector_mem_weight (adjointModule X.V)
    change X.V.smul X.V.conformalVector 1 (A.put (index j) x) = _
    rw [← A.j.conformal,← A.act,(L (index j).val).isMod.L0_weight _ _ hx,map_smul]
  down := by
    intro j w x hx
    apply eigenvector_mem_weight (L (index j).val).isMod
    rw [← A.read,A.j.conformal]
    exact (congrArg (A.get (index j)) ((adjointModule X.V).L0_weight w x hx)).trans
      (map_smul _ _ _)

theorem target_nat (s : Spectrum L) (j : ZMod p) : ∃ n : ℕ, (L (j,0)).h = n := by
  obtain ⟨k,h⟩ := s.residue j 0 _ (L (j,0)).realized
  simp only [mul_zero,ZMod.val_zero,Nat.cast_zero,zero_div,zero_add] at h
  have pos : 0 ≤ k := by
    by_contra! lt
    have z := (s.positive j 0 _ (L (j,0)).realized (by rw [h,Complex.intCast_re]; exact_mod_cast lt.le)).2.2
    rw [h] at z
    exact (ne_of_lt lt) (by exact_mod_cast z)
  exact ⟨k.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg pos).symm)⟩

theorem target_realized (A : Copy U Y L (H p 1)) (hy : Good Y)
    (fin : C2Cofinite U.V) (s : Spectrum L)
    (simple : ∀ x, (L x).isMod.IsIrreducible) (v : Test U.V) :
    Realized v.k (fun z => ∑ j, actual simple v z j 0) := by
  refine ⟨Y,hy.2.1,hy.2.2,A.j.f v.v,include_square A.j v.mem,fun z => ?_⟩
  refine Eq.trans ?_ ((A.asSum vertIndex).read hy.1 fin (target_nat s) v.v z)
  apply Finset.sum_congr rfl
  intro j _
  rw [actual,columnAt,traceBlock_coe]
  rfl

#print axioms Copy.asSum
#print axioms target_realized
end MonsterRoute.Canonical.Subdivision
