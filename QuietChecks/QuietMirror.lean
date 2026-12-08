import CopyTrace
import MirrorExtension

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
#print axioms quiet_edge_of_traces
end MonsterRoute.Canonical.Subdivision
