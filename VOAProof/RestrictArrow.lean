import VOA.Huang.Intertwining

/-! Restrict an ordinary intertwiner to two submodules when the
outputs lie in a third. No splitting or projector is required. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA
set_option maxHeartbeats 1000000
variable {D A B P X Y Z : Type} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {W : VertexOperatorAlgebra D}
    {a : OrdVModule W A} {b : OrdVModule W B} {p : OrdVModule W P}
    {x : OrdVModule W X} {y : OrdVModule W Y} {z : OrdVModule W Z}

def Respects (a : OrdVModule W A) (x : OrdVModule W X) (f : A →ₗ[ℂ] X) : Prop :=
  ∀ u k v, f (mode (a.YM u) k v) = mode (x.YM u) k (f v)

theorem restrict_arrow {I} (i : IsIntertwiningOperator x y z I)
    {f : A →ₗ[ℂ] X} {g : B →ₗ[ℂ] Y} {h : P →ₗ[ℂ] Z}
    (r : Respects a x f) (s : Respects b y g) (t : Respects p z h)
    (inj : Function.Injective h)
    (inside : ∀ n u v, I n (f u) (g v) ∈ LinearMap.range h) :
    ∃ J : ↥(intertwiningSpace a b p), ∀ n u v, h (J.val n u v) = I n (f u) (g v) := by
  choose F e using (show ∀ n u v, ∃ w, h w = I n (f u) (g v) from inside)
  let J : IntertwiningModes A B P := fun n => LinearMap.mk₂ ℂ (F n)
    (fun u v w => inj (by rw [map_add,e,e,e,map_add,map_add,LinearMap.add_apply]))
    (fun c u v => inj (by rw [map_smul,e,e,map_smul,map_smul,LinearMap.smul_apply]))
    (fun u v w => inj (by rw [map_add,e,e,e,map_add,map_add]))
    (fun c u v => inj (by rw [map_smul,e,e,map_smul,map_smul]))
  have eq (n u v) : h (J n u v) = I n (f u) (g v) := e n u v
  refine ⟨⟨J,show IsIntertwiningOperator a b p J from ⟨?_,?_,?_⟩⟩,eq⟩
  · intro u v n
    obtain ⟨k,q⟩ := i.truncation (f u) (g v) n
    exact ⟨k,fun m l => inj (by rw [eq,q m l,map_zero])⟩
  · intro u n
    apply LinearMap.ext
    intro v
    apply inj
    have l : f (a.Lm1 u) = x.Lm1 (f u) := r _ _ _
    rw [LinearMap.smul_apply,map_smul,eq,eq,l,i.L_neg_one,LinearMap.smul_apply]
  · intro d u v l m n
    apply inj
    have q (F : ℤ → P) : h (∑ᶠ i, F i) = ∑ᶠ i, h (F i) :=
      h.toAddMonoidHom.map_finsum_of_injective inj F
    rw [q,q]
    unfold Respects at r s t
    simp only [map_smul,map_sub,t,eq,r,s]
    exact i.jacobi d (f u) (g v) l m n

#print axioms restrict_arrow
end MonsterRoute.Channels
