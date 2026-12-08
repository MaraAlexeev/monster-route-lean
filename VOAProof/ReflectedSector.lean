import ChargeReflection

/-! Use the charge reflection to place the integral twisted sector
in an ordinary eigenspace. The inputs describe three spaces in a
common auxiliary VOA. They contain no map comparing the two sectors. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

variable {B C M : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup M] [Module ℂ M] {V : VertexOperatorAlgebra B}
  {R : VertexOperatorAlgebra C} {r : Roots W} {g : Aut V} {a : ℂ}
  {op : C → ℤ → M → M} {S : Submodule ℂ M}

structure Sectors (D : Neutral r R) (J : FixedCopy R g) (a : ℂ)
    (op : C → ℤ → M → M) (S : Submodule ℂ M) where
  charge : ℂ
  ordinary : B →ₗ[ℂ] A
  back : A →ₗ[ℂ] B
  left : ∀ y ∈ part g a, back (ordinary y) = y
  right : ∀ v, r.Peak (-1) charge v → ordinary (back v) = v
  phase : ∀ v, r.Peak (-1) charge v → back v ∈ part g a
  action : ∀ u i y, y ∈ part g a →
    ordinary (V.smul (J.j.f u) i y) = W.smul (D.put u) i (ordinary y)
  twisted : M →ₗ[ℂ] A
  peak : ∀ x ∈ S, r.Peak 1 charge (twisted x)
  live : ∃ x ∈ S, twisted x ≠ 0
  closed : ∀ u i x, x ∈ S → op u i x ∈ S
  fields : ∀ u i x, x ∈ S →
    twisted (op u i x) = W.smul (D.put u) i (twisted x)

variable {D : Neutral r R} {J : FixedCopy R g}

def adjusted (D : Neutral r R) (J : FixedCopy R g) : FixedCopy R g where
  j := J.j.comp D.symmetry
  range := by
    intro y
    rw [J.range]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨u,hu⟩ := D.onto x
      exact ⟨u,congrArg J.j.f hu⟩
    · rintro ⟨x,rfl⟩
      exact ⟨D.act x,rfl⟩

/-- The two actions match after changing the identification of the fixed
algebra. This is the step where reflecting only the charged vector
and leaving the neutral identification untouched would fail. -/
theorem place_by_reflection (T : Sectors D J a op S) {n : ℕ}
    (per : g^n = 1) (pr : IsPrimitiveRoot a n) : Placement R op S n V := by
  let q := T.back.comp (r.flip.toLinearEquiv.toLinearMap.comp T.twisted)
  have peak (x) (hx : x ∈ S) := (r.peak_flip 1 T.charge _).mpr (T.peak x hx)
  have partq (x) (hx : x ∈ S) : q x ∈ part g a := T.phase _ (peak x hx)
  have recover (x) (hx : x ∈ S) : T.ordinary (q x) = r.flip (T.twisted x) :=
    T.right _ (peak x hx)
  refine ⟨g,a,adjusted D J,q,per,pr,?_,partq,?_⟩
  · intro u i x hx
    change q _ = V.smul (J.j.f (D.act u)) i (q x)
    have hy : V.smul (J.j.f (D.act u)) i (q x) ∈ part g a := by
      rw [mem,g.map_smul',J.fx,mem.mp (partq x hx),V.smul_smul_right]
    rw [← T.left _ hy,T.action _ _ _ (partq x hx),recover x hx,D.intertwine,
      ← r.flip.map_smul',← T.fields u i x hx]
    rfl
  obtain ⟨x,hx,nz⟩ := T.live
  refine ⟨x,hx,fun zero => nz (r.flip.toLinearEquiv.injective ?_)⟩
  change r.flip (T.twisted x) = r.flip 0
  rw [← recover x hx,zero,map_zero,map_zero]

#print axioms place_by_reflection
#check place_by_reflection
end MonsterRoute.Reflection
