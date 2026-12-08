import RestrictSimple
import RestrictArrow
import VacuumRegular

/-! A regularity criterion using only ordinary modules over the neutral
theory and single integral intertwining coefficients. No hypotheses
on radicals or simultaneous products of these intertwiners occur. -/
noncomputable section
namespace MonsterRoute.Products.Clifford
open VOA VOA.VertexOperatorAlgebra Module Canonical.ZhuTest
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {A D M G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup G] [Fintype G]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra D}
    {j : Inclusion W V}

theorem ordinary_action (j : Inclusion W V) (T : OrdVModule V M) :
    IsIntertwiningOperator (restrict j (adjointModule V)) (restrict j T) (restrict j T)
      (moduleModes T) := by
  have h := isIntertwiningOperator_moduleModes T
  refine ⟨h.truncation,?_,fun u => h.jacobi (j.f u)⟩
  intro v n
  have t : (restrict j (adjointModule V)).Lm1 v = (adjointModule V).Lm1 v := by
    unfold OrdVModule.Lm1
    change mode ((adjointModule V).YM (j.f W.conformalVector)) 0 v = _
    rw [j.conformal]
  rw [t]
  exact h.L_neg_one v n

def IntegralLink (B X Y : LWModule W) : Prop :=
  ∃ I : ↥(intertwiningSpace B.isMod X.isMod Y.isMod),
    ∃ k : ℤ, ∃ u x, I.val k u x ≠ 0

def IntegralOrbit (B : G → LWModule W) : Prop :=
  ∀ X : LWModule W, X.IsIrreducibleLW → ∀ Y : G → LWModule W,
    (∀ i, (Y i).IsIrreducibleLW) → (∀ i, IntegralLink (B i) X (Y i)) → ∃ i, HasVacuum (Y i)

namespace Graded
variable (K : Graded j G) {B : G → LWModule W}

structure Models (K : Graded j G) (B : G → LWModule W) where
  put : ∀ i, (B i).carrier →ₗ[ℂ] A
  range : ∀ i, LinearMap.range (put i) = K.part i
  act : ∀ i, Channels.Respects (B i).isMod (restrict j (adjointModule V)) (put i)

variable (E : K.Models B) {P : LWModule V} (ir : P.IsIrreducibleLW)
    {S : Submodule ℂ P.carrier} (s : Atom (restrict j P.isMod).toWeakModule S)

include E in
omit [Fintype G] in
theorem link (i : G) (t : Atom (restrict j P.isMod).toWeakModule (K.move P.isMod i S)) :
    IntegralLink (B i) s.model t.model := by
  obtain ⟨I,h⟩ := Channels.restrict_arrow (ordinary_action j P.isMod) (E.act i)
    (show Channels.Respects s.ordinary (restrict j P.isMod) S.subtype from fun _ _ _ => rfl)
    (show Channels.Respects t.ordinary (restrict j P.isMod) (K.move P.isMod i S).subtype from fun _ _ _ => rfl)
    (Submodule.subtype_injective _) (by
      intro n u x
      rw [Submodule.range_subtype]
      by_cases z : ∃ k : ℤ, (k:ℂ) = n
      · obtain ⟨k,rfl⟩ := z
        rw [moduleModes_apply_intCast]
        exact K.into P.isMod ((E.range i).le ⟨u,rfl⟩) k x.property
      rw [moduleModes_of_not_int _ (not_exists.mp z)]
      exact zero_mem _)
  refine ⟨I,?_⟩
  by_contra! no
  apply t.2.1
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨v,m,k,y,a,rfl⟩
  obtain ⟨u,rfl⟩ := (E.range i).ge m
  have z := h k u ⟨y,a⟩
  rw [moduleModes_apply_intCast] at z
  exact z.symm.trans ((congrArg (K.move P.isMod i S).subtype (no k u ⟨y,a⟩)).trans (map_zero _))

include E ir in
theorem vacuum (test : IntegralOrbit B) : HasVacuum P := by
  obtain ⟨S,s⟩ := K.atom P.isMod ir
  have t (i) := (K.translations P.isMod ir).atom_move i s
  obtain ⟨i,x,n,d⟩ := test s.model s.simple (fun i => (t i).model) (fun i => (t i).simple)
    (fun i => K.link E s i (t i))
  refine ⟨x.val,fun e => n (Subtype.ext e),?_⟩
  rw [← j.conformal]
  exact congrArg (K.move P.isMod i S).subtype d

include E in
theorem regular (sf : StronglyFinite V) (test : IntegralOrbit B) :
    StronglyRational V ∧ Holomorphic V :=
  vacuum_regular sf (fun _ ir => K.vacuum E ir test)

#print axioms link
#print axioms regular
end Graded
end MonsterRoute.Products.Clifford
