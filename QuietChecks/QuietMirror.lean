import CubeInversion
import SourceTrace
import MirrorExtension
import PrimeCopies

/-! Integration of the prime trace calculation, lattice mirror and cyclic
comparison. Everything here uses a single array L. In particular we
derive inversion from two holomorphic trace realizations. The cyclic
comparison avoids a separate multiplicity-one assumption on products. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Three MonsterRoute.Torsion Reflection.Single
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

theorem quiet_edge_of_law {M : Type} [AddCommGroup M] [Module ℂ M] {T : OrdVModule E.V M}
    (sr : StronglyRational U.V) (charge : U.V.centralCharge = 24)
    (s : Spectrum L) (grid : SplitFusion (U := U) L)
    (A : Copy U X L (H p p)) (B : Copy U Y L (H p 1))
    (hx : Good X) (hy : Good Y) (qx : X.quiet) (qy : Y.quiet)
    (law : (∀ i j, i = 0 ∨ j = 0 → (L (i,j)).isMod.weight 1 = ⊥) → NormalizedS L)
    (aux : Reflection.Single.Extension (U := U) L E T) :
    Mirror U L ∧ point X = point Y := by
  have q : U.quiet := by
    apply eq_bot_iff.mpr
    intro x hx
    exact A.j.inj ((show A.j.f x = 0 from (show X.V.grading 1 = ⊥ from qx).le (A.j.grade 1 hx)).trans (map_zero A.j.f).symm)
  have axes (a j : ZMod p) (h : a = 0 ∨ j = 0) : (L (a,j)).isMod.weight 1 = ⊥ := by
    rcases h with h|h
    · let i : H p p := ⟨(a,j),source.mpr h⟩
      exact quiet_of_embedding qx A.j _ (A.put i) (A.injective i) (A.act i)
    · let i : H p 1 := ⟨(a,j),target.mpr h⟩
      exact quiet_of_embedding qy B.j _ (B.put i) (B.injective i) (B.act i)
  have inv := law axes
  have weight := prime_current s sr.c2Cofinite charge inv axes
  have m := aux.mirror grid q weight
  let a : H p p →+ ZMod p := { toFun := fun i => i.val.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let b : H p 1 →+ ZMod p := { toFun := fun i => i.val.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have ia : Function.Bijective a := (horizIndex (p := p)).symm.bijective
  have ib : Function.Injective b := fun i j e =>
    Subtype.ext (Prod.ext e ((target.mp i.property).trans (target.mp j.property).symm))
  exact ⟨m,A.reflected B hx hy hp.out.one_lt a ia b ib
    (fun i => ⟨⟨i.val.swap,target.mpr (source.mp i.property)⟩,rfl,rfl⟩) m⟩

theorem quiet_edge_of_traces {M : Type} [AddCommGroup M] [Module ℂ M] {T : OrdVModule E.V M}
    (sr : StronglyRational U.V) (charge : U.V.centralCharge = 24)
    (s : Spectrum L) (grid : SplitFusion (U := U) L)
    (A : Copy U X L (H p p)) (B : Copy U Y L (H p 1))
    (hx : Good X) (hy : Good Y) (qx : X.quiet) (qy : Y.quiet)
    (cube : Cube Test.k (actual grid.simple)) (aux : Reflection.Single.Extension (U := U) L E T) :
    Mirror U L ∧ point X = point Y :=
  quiet_edge_of_law sr charge s grid A B hx hy qx qy
    (fun axes => cube_S sr charge s grid.simple grid.faithful axes cube) aux

#print axioms quiet_edge_of_law
#print axioms Copy.asSum
#print axioms target_realized
#print axioms quiet_edge_of_traces
end MonsterRoute.Canonical.Subdivision
