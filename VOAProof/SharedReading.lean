import OneIntertwiner

/-! A common nonzero matrix coefficient forces two generating
phases to be isomorphic. Extend one matched pair by all fixed
modes. Jacobi makes the resulting span stable. -/
noncomputable section
namespace MonsterRoute.Products.FixedCopy
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 850000
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {R : VertexOperatorAlgebra C} {g : Aut V} {z : Aut W} {n : ℕ} {a : ℂ}
  (I : FixedCopy R g) (J : FixedCopy R z)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

def both (u : C) : P := (I.j.f u,J.j.f u)

def orbit (x : A) (y : B) : Space :=
  Submodule.span ℂ {t | ∃ u k, t = act V W (both I J u) k (x,y)}

theorem in_orbit (x : A) (y : B) (u k) :
    act V W (both I J u) k (x,y) ∈ orbit I J x y :=
  Submodule.subset_span ⟨u,k,rfl⟩

theorem start (x : A) (y : B) : (x,y) ∈ orbit I J x y := by
  simpa [act,both,I.j.hom.map_vacuum,J.j.hom.map_vacuum,
    PreVertexAlgebra.smul_vacuum_left] using in_orbit I J x y R.vacuum (-1)

theorem closed {x : A} {y : B} (u k) {t : P} (h : t ∈ orbit I J x y) :
    act V W (both I J u) k t ∈ orbit I J x y := by
  have le : orbit I J x y ≤ (orbit I J x y).comap (left V W (both I J u) k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,l,rfl⟩
    refine (rebracket V W (orbit I J x y) (both I J u) (both I J v) (x,y)).mpr ?_ k l
    intro i j
    have eq : act V W (both I J u) i (both I J v) = both I J (R.smul u i v) :=
      Prod.ext (I.j.hom.map_smul _ _ _).symm (J.j.hom.map_smul _ _ _).symm
    rw [eq]
    exact in_orbit _ _ _ _ _ _
  exact le h

theorem second {x : A} {y : B} (hy : y ∈ part z a) {t : P} (ht : t ∈ orbit I J x y) :
    t.2 ∈ part z a := by
  have le : orbit I J x y ≤ (part z a).comap (LinearMap.snd ℂ A B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,l,rfl⟩
    have h := multiply (fixed.mpr (J.fx v)) hy l
    rw [one_mul] at h
    exact h
  exact le ht

theorem lift_first (c : Cycle g z n) (nz : a ≠ 0) {x : A} (hx : x ∈ part g a)
    (ne : x ≠ 0) (y : B) {v} (hv : v ∈ part g a) : ∃ w, (v,w) ∈ orbit I J x y := by
  have le := phase_span c.simple c.pos c.per one_ne_zero nz (one_pow n) hx ne
    ((orbit I J x y).map (LinearMap.fst ℂ A B)) (by
      intro u hu i
      obtain ⟨b,rfl⟩ := (I.range _).mp (fixed.mp hu)
      exact ⟨_,in_orbit I J x y b i,rfl⟩)
  rw [one_mul] at le
  obtain ⟨⟨t,w⟩,h,rfl⟩ := le hv
  exact ⟨w,h⟩

theorem vertical (c : Cycle g z n) (nz : a ≠ 0) {x : A} {y : B} (hy : y ∈ part z a)
    (f : A →ₗ[ℂ] ℂ) (q : B →ₗ[ℂ] ℂ) (ne : q y ≠ 0)
    (read : ∀ u k, f (V.smul (I.j.f u) k x) = q (W.smul (J.j.f u) k y)) :
    ∀ v, (0,v) ∈ orbit I J x y → v = 0 := by
  have eq : orbit I J x y ≤ LinearMap.ker (f.comp (LinearMap.fst ℂ A B) - q.comp (LinearMap.snd ℂ A B)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,rfl⟩
    exact sub_eq_zero.mpr (read u k)
  intro v hv
  by_contra bad
  have le := phase_span c.simple' c.pos c.per' one_ne_zero nz (one_pow n) (second I J hy hv) bad
    ((orbit I J x y).comap (LinearMap.inr ℂ A B)) (by
      intro u hu i
      obtain ⟨b,rfl⟩ := (J.range _).mp (fixed.mp hu)
      have h := closed I J b i hv
      simp only [act,both,PreVertexAlgebra.smul_zero_right] at h
      exact h)
  rw [one_mul] at le
  have h : f 0 - q y = 0 := eq (le hy)
  simp [ne] at h

#print axioms vertical
end MonsterRoute.Products.FixedCopy
