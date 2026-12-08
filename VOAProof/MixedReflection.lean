import ChargedEnergy
import ChargedCopies

/-! Compare two cyclic extensions of the same neutral algebra through a
reflection. Neither extension needs to be the source of the mixed twist.
Their primitive phases may have unrelated labels and the two highest
spaces may occur at any pair of opposite first charges. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA Products Canonical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B C E : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup E] [Module ℂ E]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {R : VertexOperatorAlgebra C} {T : VertexOperatorAlgebra E}
  {z : Aut V} {w : Aut W} {n : ℕ} {h k : T.grading 1}

structure MixedCopies (D : Core h k R) (I : FixedCopy R z) (J : FixedCopy R w) (n : ℕ) where
  a : ℂ
  b : ℂ
  pa : IsPrimitiveRoot a n
  pb : IsPrimitiveRoot b n
  p : ℂ
  q : ℂ
  first : A →ₗ[ℂ] E
  second : B →ₗ[ℂ] E
  peak : ∀ x ∈ part z a, HighestAt h k p q (first x)
  live : ∃ x ∈ part z a, first x ≠ 0
  faithful : ∀ y ∈ part w b, second y = 0 → y = 0
  onto : ∀ v, HighestAt h k (-p) q v → ∃ y ∈ part w b, second y = v
  left : ∀ u i x, x ∈ part z a →
    first (V.smul (I.j.f u) i x) = T.smul (D.put u) i (first x)
  right : ∀ u i y, y ∈ part w b →
    second (W.smul (J.j.f u) i y) = T.smul (D.put u) i (second y)

variable {D : Core h k R} {I : FixedCopy R z} {J : FixedCopy R w}

/-- The neutral reflection and the isomorphism of extensions are both constructed. -/
theorem MixedCopies.identify (M : MixedCopies D I J n)
    (v : StronglyRational V) (w' : StronglyRational W)
    (hn : 1 < n) (pz : z^n = 1) (pw : w^n = 1)
    (quiet : R.grading 1 = ⊥) (axes : Axes h k) (e : T.grading 1) (ne : e ≠ 0)
    (he : ⁅h,e⁆ = (2:ℂ) • e) (ke : ⁅k,e⁆ = 0) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  have pos : 0 < n := by omega
  have nz := M.pa.ne_zero pos.ne'
  obtain ⟨r,N,rh,rk,eq⟩ := D.reflection quiet axes e ne he ke
  have peak (i j x) : r.Peak i j x ↔ HighestAt h k i j x := by rw [Roots.Peak,rh,rk]; rfl
  obtain ⟨l,hl,per,fx⟩ := relabel pos pw M.pa M.pb
  let K : FixedCopy R (w^l) := ⟨J.j,fun x => (fx x).trans (J.range x)⟩
  let L := adjusted N K
  let f := M.second.comp (part w M.b).subtype
  have inj : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.mpr fun y t =>
    Subtype.ext (M.faithful _ y.property t)
  obtain ⟨d,hd⟩ := f.exists_leftInverse_of_injective inj
  let back := (part w M.b).subtype.comp d
  have left (y) (hy : y ∈ part w M.b) : back (M.second y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hd ⟨y,hy⟩)
  let P := avg z n M.a
  have m (x) : P x ∈ part z M.a := avg_mem pz nz M.pa.pow_eq_one x
  let F := back.comp (r.flip.toLinearEquiv.toLinearMap.comp (M.first.comp P))
  have into (x) : F x ∈ part w M.b := (d _).property
  have recover (x) : M.second (F x) = r.flip (M.first (P x)) := by
    obtain ⟨y,hy,eqy⟩ := M.onto _ ((peak _ _ _).mp
      ((r.peak_flip _ _ _).mpr ((peak _ _ _).mpr (M.peak _ (m x)))))
    change M.second (back (r.flip (M.first (P x)))) = _
    rw [← eqy,left y hy]
  apply I.compare L F _ _ _ v w' hn pz per M.pa
  · intro u i x
    have mem' := multiply (fixed.mpr (J.fx (N.act u))) (into x) i
    rw [one_mul] at mem'
    change F _ = W.smul (J.j.f (N.act u)) i (F x)
    rw [← left _ (into _),← left _ mem',recover,M.right _ _ _ (into x),recover,← eq,
      N.intertwine,← r.flip.map_smul',eq]
    unfold P
    rw [avg_act _ _ _ (I.fx _),M.left _ _ _ (m x)]
  · intro x _
    exact mem.mpr (hl ▸ power (into x) l)
  · obtain ⟨x,hx,nonzero⟩ := M.live
    refine ⟨x,hx,fun zero => nonzero (r.flip.toLinearEquiv.injective ?_)⟩
    have t := recover x
    change r.flip (M.first x) = r.flip 0
    unfold P at t
    rw [avg_self pos nz hx,zero,map_zero] at t
    rw [← t,map_zero]

#print axioms MixedCopies.identify
end MonsterRoute.Reflection
