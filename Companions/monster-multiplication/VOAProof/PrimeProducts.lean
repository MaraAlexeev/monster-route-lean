import PrimePresentation

/-! Products respect the label grading automatically. Project a
vertex product to any simple output and use the ordinary fusion rule. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Products.Clifford
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem project_arrow {A B C P Q R U : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup U] [Module ℂ U] {V : VertexOperatorAlgebra U}
    {a : OrdVModule V A} {b : OrdVModule V B} {c : OrdVModule V C}
    {p : OrdVModule V P} {q : OrdVModule V Q} {r : OrdVModule V R}
    {f : A →ₗ[ℂ] P} {g : B →ₗ[ℂ] Q} {h : R →ₗ[ℂ] C} {I}
    (t : IsIntertwiningOperator p q r I) (l : Channels.Respects a p f)
    (m : Channels.Respects b q g) (s : Channels.Respects r c h) :
    ∃ J : ↥(intertwiningSpace a b c), ∀ n u v, J.val n u v = h (I n (f u) (g v)) := by
  let Y : IntertwiningModes A B C := fun n => LinearMap.mk₂ ℂ
    (fun u v => h (I n (f u) (g v)))
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
  refine ⟨⟨Y,show IsIntertwiningOperator a b c Y from ⟨?_,?_,?_⟩⟩,fun _ _ _ => rfl⟩
  · intro u v n
    obtain ⟨k,hk⟩ := t.truncation (f u) (g v) n
    exact ⟨k,fun i hi => (congrArg h (hk i hi)).trans (map_zero h)⟩
  · intro u n
    apply LinearMap.ext
    intro v
    change h (I n (f (a.Lm1 u)) (g v)) = -n • h (I (n-1) (f u) (g v))
    rw [show f (a.Lm1 u) = p.Lm1 (f u) from l _ _ _,t.L_neg_one,LinearMap.smul_apply,map_smul]
  · intro u x y d k n
    have eq := congrArg h (t.jacobi u (f x) (g y) d k n)
    change h (∑ᶠ i, IsIntertwiningOperator.jacL q r I u (f x) (g y) d k n i) =
        h (∑ᶠ i, IsIntertwiningOperator.jacR p I u (f x) (g y) d k n i) at eq
    rw [map_finsum h (IsIntertwiningOperator.jacL_support_finite t.truncation ..),
      map_finsum h (IsIntertwiningOperator.jacR_support_finite I u (f x) (g y) d k n)] at eq
    unfold Channels.Respects at l m s
    simp only [IsIntertwiningOperator.jacL,IsIntertwiningOperator.jacR,map_smul,map_sub,s,← m,← l] at eq
    exact eq

variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}
    {S : AddSubgroup (Label n)}

namespace Presentation
variable {A : Presentation U X L S} (C : A.Coordinates)

theorem keep {x} {i : S} (off : ∀ j, j ≠ i → C.get j x = 0) :
    x ∈ LinearMap.range (A.put i) := by
  refine ⟨C.get i x,?_⟩
  have h := C.total x
  rw [Finset.sum_eq_single i] at h
  · exact h
  · exact fun j _ ne => by rw [off j ne,map_zero]
  · simp

include C in
theorem products (fusion : FusionSupport U L) (i j : S) (v w k) :
    X.V.smul (A.put i v) k (A.put j w) ∈ LinearMap.range (A.put (i+j)) := by
  apply keep C
  intro b ne
  let P := restrict A.j (adjointModule X.V)
  obtain ⟨J,eq⟩ := project_arrow (ordinary_action A.j (adjointModule X.V))
    (show Channels.Respects (L i.val).isMod P (A.put i) from A.act i)
    (show Channels.Respects (L j.val).isMod P (A.put j) from A.act j)
    (show Channels.Respects P (L b.val).isMod (C.get b) from C.read b)
  have z : J = 0 := by
    by_contra nz
    exact ne (Subtype.ext (fusion _ _ _ J nz))
  have t := eq k v w
  rw [moduleModes_apply_intCast,z] at t
  exact t.symm

include C in
theorem base (simple : (L 0).isMod.IsIrreducible) (dis : Distinct U L)
    (nz : U.V.vacuum ≠ 0)
    (f : (L 0).carrier ≃ₗ[ℂ] U.A)
    (act : ∀ u k v, f (mode ((L 0).isMod.YM u) k v) = U.V.smul u k (f v)) :
    LinearMap.range (A.put 0) = LinearMap.range A.j.f := by
  have into : LinearMap.range A.j.f ≤ LinearMap.range (A.put 0) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := f.surjective u
    apply keep C
    intro i ne
    by_contra t
    have z := dis 0 i.val ((C.get i).comp (A.j.f.comp f.toLinearMap)) (by
      intro x k y
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act,A.j.hom.map_smul,C.read]) ⟨v,t⟩
    exact ne (Subtype.ext z.symm)
  let T : WeakModule.Submodule' (L (0:S).val).isMod.toWeakModule :=
    { carrier := (LinearMap.range A.j.f).comap (A.put 0)
      act_mem := by
        rintro u k x ⟨v,h⟩
        exact ⟨U.V.smul u k v,(A.j.hom.map_smul u k v).trans
          ((congrArg (X.V.smul (A.j.f u) k) h).trans (A.act 0 u k x).symm)⟩ }
  obtain ⟨x,hx⟩ := into (show A.j.f U.V.vacuum ∈ LinearMap.range A.j.f from ⟨_,rfl⟩)
  have top : T.carrier = ⊤ := (simple.2 T).resolve_left (fun e => by
    have z : x = 0 := e.le (show x ∈ T.carrier from ⟨_,hx.symm⟩)
    exact nz (A.j.inj (hx.symm.trans (by rw [z,map_zero,map_zero]))))
  refine le_antisymm ?_ into
  rintro _ ⟨y,rfl⟩
  exact (show y ∈ T.carrier from top.ge trivial)

#print axioms products
#print axioms base
end Presentation
end MonsterRoute.Canonical.Subdivision
