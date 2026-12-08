import WeightTransfer
import ModuleVacuum
import Extension
import VOA.Classification.COne.Statement
import VOA.Modularity.BuhlSpanningData
import VOA.Modules.ZhuBijection

/-! The smaller-order step in the positivity induction. In an arbitrary
ordinary module over a nice algebra, translation kills every vector of
nonpositive real weight. A simple constituent embedded over a conformal
subalgebra at such a weight must therefore be the vacuum. -/
noncomputable section
namespace MonsterRoute.WeightTransfer
open VOA VOA.VertexOperatorAlgebra VOA.Classification.COne Canonical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {A B M F : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup F] [Module ℂ F]
    {V : VertexOperatorAlgebra A} {U : VertexOperatorAlgebra B}

private theorem adjoint_zero (nv : V.vacuum ≠ 0) {a : ℂ} (le : a.re ≤ 0)
    (x : A) (hx : x ∈ (adjointModule V).weight a) : V.smul V.conformalVector 0 x = 0 := by
  by_cases z : x = 0
  · rw [z]
    exact map_zero (mode (V.Y V.conformalVector) 0)
  obtain ⟨k,e⟩ := (hasConformalWeight_adjoint V nv).2 a (fun eq => z (eq.le hx))
  have ha : a = 0 := by
    rw [e] at le ⊢
    simp only [zero_add,Complex.natCast_re] at le ⊢
    have h : k ≤ 0 := by exact_mod_cast le
    simp [Nat.eq_zero_of_le_zero h]
  rw [ha] at hx
  have eq : (adjointModule V).weight 0 = V.grading 0 := by
    change adjWeight V 0 = _
    simpa using adjWeight_cast V 0
  rw [eq,V.vacuum_grade] at hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  change mode (V.Y V.conformalVector) 0 (c • V.vacuum) = 0
  rw [map_smul,show mode (V.Y V.conformalVector) 0 V.vacuum = 0 from
    V.smul_vacuum_nonneg _ le_rfl,smul_zero]

theorem translation_zero (nice : Nice V) (N : OrdVModule V M) {a : ℂ} (le : a.re ≤ 0)
    (x : M) (hx : x ∈ N.weight a) : N.toWeakModule.act V.conformalVector 0 x = 0 := by
  refine mode_zero N nice.1.rational a _ _ ?_ x hx
  intro D _ _ T irr y hy
  by_cases z : y = 0
  · rw [z,WeakModule.act_def,map_zero]
  have live : T.weight a ≠ ⊥ := fun eq => z (eq.le hy)
  have ex : Nonempty (ModuleEquiv V T (adjointModule V)) := by
    by_contra no
    exact le.not_gt (nice.2 D T irr ⟨fun e => no ⟨e⟩⟩ a live)
  obtain ⟨e⟩ := ex
  apply e.toLinearEquiv.injective
  rw [map_zero,e.map_act]
  exact adjoint_zero nice.1.toStronglyFinite.vacuum_ne_zero le _ (e.maps_weight hy)

theorem vacuum (simple : U.IsSimple) (T : OrdVModule U F) (ir : T.IsIrreducible)
    {x : F} (nx : x ≠ 0) (dx : T.toWeakModule.act U.conformalVector 0 x = 0) :
    Nonempty (ModuleEquiv U T (adjointModule U)) := by
  let f := ModuleVacuum.create T.toWeakModule x
  have h := ModuleVacuum.intertwines (T := T.toWeakModule) dx
  have live : f U.vacuum = x := (T.toWeakModule.act_vacuum (-1) x).trans (by simp)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (simple.2 _ ?_).resolve_right (fun eq => nx (live.symm.trans (eq.ge trivial)))
    intro u y k hy
    exact (h u k y).trans (by rw [show f y = 0 from hy,WeakModule.act_def,map_zero])
  have sur : Function.Surjective f := by
    let S : WeakModule.Submodule' T.toWeakModule :=
      { carrier := LinearMap.range f
        act_mem := by
          rintro u k _ ⟨y,rfl⟩
          exact ⟨_,h u k y⟩ }
    exact LinearMap.range_eq_top.mp ((ir.2 S).resolve_left
      (fun eq => nx (eq.le (show x ∈ S.carrier from ⟨_,live⟩))))
  let e : ModuleEquiv U (adjointModule U) T := ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩, h⟩
  exact ⟨e.symm⟩

theorem restrict (simple : U.IsSimple) (j : Inclusion U V) (nice : Nice V)
    (N : OrdVModule V M) (T : OrdVModule U F) (ir : T.IsIrreducible)
    (f : F →ₗ[ℂ] M) (inj : Function.Injective f)
    (act : ∀ u k y, f (T.toWeakModule.act u k y) = N.toWeakModule.act (j.f u) k (f y))
    {a : ℂ} (live : T.weight a ≠ ⊥) (le : a.re ≤ 0) :
    Nonempty (ModuleEquiv U T (adjointModule U)) := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  have mem : f x ∈ N.weight a := by
    apply eigenvector_mem_weight
    have e := act U.conformalVector 1 x
    rw [j.conformal,WeakModule.act_def,T.L0_weight _ _ hx,map_smul] at e
    exact e.symm
  apply vacuum simple T ir nx
  apply inj
  rw [act,j.conformal,map_zero,translation_zero nice N le _ mem]

#print axioms translation_zero
#print axioms vacuum
#print axioms restrict
end MonsterRoute.WeightTransfer
