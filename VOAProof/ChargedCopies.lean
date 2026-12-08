import ChargeSymmetry
import ReflectionRoute

/-! Data read from the summands of an auxiliary extension. No Weyl
element, opposite current, symmetry of the fixed algebra or comparison
between the two moving sectors is part of the input. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

open Fractional
variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
  {g : Aut V} {h k : W.grading 1}

def original (g : Aut V) : FixedCopy (fixedTheory g) g where
  j := forgetFixed g
  range := fun x => ⟨fun t => ⟨⟨x,fixed_mem g t⟩,rfl⟩,by
    rintro ⟨u,rfl⟩
    exact u.property _ (Subgroup.mem_zpowers _)⟩

theorem fixed_quiet (q : V.grading 1 = ⊥) : (fixedTheory g).grading 1 = ⊥ := by
  apply bot_unique
  intro x hx
  have m := (forgetFixed g).grade 1 hx
  rw [q,Submodule.mem_bot,← map_zero (forgetFixed g).f] at m
  exact (forgetFixed g).inj m

structure Copies (D : Core h k (fixedTheory g)) (s : Sample g (orderOf g)) (a : ℂ) where
  charge : ℂ
  ordinary : B →ₗ[ℂ] A
  faithful : ∀ x ∈ part g a, ordinary x = 0 → x = 0
  onto : ∀ v, HighestAt h k (-1) charge v → ∃ y ∈ part g a, ordinary y = v
  action : ∀ u i y, y ∈ part g a →
    ordinary (V.smul ((forgetFixed g).f u) i y) = W.smul (D.put u) i (ordinary y)
  twisted : s.carrier →ₗ[ℂ] A
  peak : ∀ x ∈ integral s.twist, HighestAt h k 1 charge (twisted x)
  inj : ∀ x ∈ integral s.twist, twisted x = 0 → x = 0
  fields : ∀ u i x, x ∈ integral s.twist →
    twisted (firstModes s.twist u i x) = W.smul (D.put u) i (twisted x)

variable {s : Sample g (orderOf g)} {a : ℂ} {D : Core h k (fixedTheory g)}

theorem Copies.from_roots (T : Copies D s a) (pr : IsPrimitiveRoot a (orderOf g))
    (roots : ∃ r : Roots W, r.h = h.val ∧ r.k = k.val)
    {Y : Obj} (use : usesFirst s.twist Y) : Auxiliary s := by
  obtain ⟨r,N,rh,rk,eq⟩ := D.with_roots roots
  have peak (i j x) : r.Peak i j x ↔ HighestAt h k i j x := by rw [Roots.Peak,rh,rk]; rfl
  let f := T.ordinary.comp (part g a).subtype
  have inj : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.mpr fun x m =>
    Subtype.ext (T.faithful _ x.property m)
  obtain ⟨d,inv⟩ := f.exists_leftInverse_of_injective inj
  let back := (part g a).subtype.comp d
  have left (y) (hy : y ∈ part g a) : back (T.ordinary y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun inv ⟨y,hy⟩)
  obtain ⟨_,_,⟨P⟩⟩ := use
  have into (x) : P.p x ∈ integral s.twist := P.range.le ⟨x,rfl⟩
  refine ⟨A,_,_,W,r,N,original g,a,pr,⟨⟨T.charge,T.ordinary,back,left,?_,fun v _ =>
    (d v).property,?_,T.twisted,fun x m => (peak _ _ _).mpr (T.peak x m),?_,?_,?_⟩⟩⟩
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := T.onto v ((peak _ _ _).mp hv)
    rw [left _ hy]
  · intro u i y hy
    rw [eq]
    exact T.action u i y hy
  · obtain ⟨x,_,nz⟩ := P.live
    exact ⟨_,into x,fun t => nz (T.inj _ (into x) t)⟩
  · intro u i x hx
    obtain ⟨y,rfl⟩ := P.range.ge hx
    rw [← P.intertwine]
    exact into _
  · intro u i x hx
    rw [eq,T.fields u i x hx]

theorem Copies.auxiliary (T : Copies D s a) (pr : IsPrimitiveRoot a (orderOf g))
    (q : V.grading 1 = ⊥) (axes : Axes h k) (e : W.grading 1) (ne : e ≠ 0)
    (he : ⁅h,e⁆ = (2:ℂ) • e) (ke : ⁅k,e⁆ = 0)
    {Y : Obj} (use : usesFirst s.twist Y) : Auxiliary s := by
  obtain ⟨r,_,rh,rk,_⟩ := D.reflection (fixed_quiet q) axes e ne he ke
  exact T.from_roots pr ⟨r,rh,rk⟩ use

#print axioms fixed_quiet
#print axioms Copies.auxiliary
end MonsterRoute.Reflection
