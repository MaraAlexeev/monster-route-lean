import Factor

noncomputable section
namespace MonsterRoute
open VOA
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B} {W : VertexOperatorAlgebra C}

theorem Inclusion.factor_apply (j : Inclusion V W) (i : Inclusion U W)
    (h : ∀ a, i.f a ∈ LinearMap.range j.f) (a : A) :
    j.f ((j.factor i h).f a) = i.f a :=
  congrArg Subtype.val ((LinearEquiv.ofInjective j.f j.inj).apply_symm_apply ⟨i.f a,h a⟩)

variable (j : Inclusion V W) (h : Function.Bijective j.f)

def Inclusion.push (g : Aut V) : Aut W := by
  let b := LinearEquiv.ofBijective j.f h
  let t := (b.symm.trans g.toLinearEquiv).trans b
  have eq (x) : t (j.f x) = j.f (g x) := by
    change b (g (b.symm (b x))) = _
    rw [b.symm_apply_apply]; rfl
  refine { toLinearEquiv := t
           map_vacuum := ?_
           map_omega := ?_
           map_smul' := ?_ }
  · intro x n y
    obtain ⟨a,rfl⟩ := h.2 x
    obtain ⟨c,rfl⟩ := h.2 y
    rw [← j.hom.map_smul,eq,eq,eq,g.map_smul',j.hom.map_smul]
  · rw [← j.hom.map_vacuum,eq,g.map_vacuum]
  · rw [← j.conformal,eq,g.map_omega]

theorem Inclusion.push_apply (g : Aut V) (x : B) : j.push h g (j.f x) = j.f (g x) := by
  let b := LinearEquiv.ofBijective j.f h
  change b (g (b.symm (b x))) = _
  rw [b.symm_apply_apply]; rfl

def Inclusion.pushHom : Aut V →* Aut W where
  toFun := j.push h
  map_one' := by
    apply Aut.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := h.2 x
    exact j.push_apply h 1 a
  map_mul' g k := by
    apply Aut.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := h.2 x
    change j.push h (g*k) (j.f a) = j.push h g (j.push h k (j.f a))
    rw [push_apply,push_apply,push_apply]; rfl

theorem Inclusion.push_order (g : Aut V) : orderOf (j.push h g) = orderOf g := by
  apply orderOf_injective (j.pushHom h) _ g
  intro a b e
  apply Aut.ext
  apply LinearEquiv.ext
  intro x
  apply j.inj
  rw [← j.push_apply h,← j.push_apply h b]
  exact congrArg (fun t : Aut W => t (j.f x)) e

#print axioms Inclusion.push_order
end MonsterRoute
