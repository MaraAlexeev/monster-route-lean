import ChargedCopies
import ZhuFrames

/-! Simplicity of a cyclic fixed copy and restriction of the generator
through the fixed copy of one of its powers. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Products
set_option maxHeartbeats 1500000
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] {V : VertexOperatorAlgebra A}
    {W : VertexOperatorAlgebra B} {R : VertexOperatorAlgebra C} {g : Aut V} {n : ℕ}

theorem simple_copy (I : FixedCopy W g) (simple : V.IsSimple)
    (pos : 0 < n) (per : g^n = 1) : W.IsSimple := by
  have vac : V.vacuum ≠ 0 := by
    intro e
    apply simple.1
    refine le_bot_iff.mp fun x _ => ?_
    rw [Submodule.mem_bot,← V.smul_vacuum_neg_one x,e,V.smul_zero_right]
  refine ⟨fun e => vac ?_,fun K ideal => ?_⟩
  · have z : W.vacuum ∈ (⊥ : Submodule ℂ B) := e ▸ (show W.vacuum ∈ (⊤ : Submodule ℂ B) from trivial)
    rw [Submodule.mem_bot] at z
    rw [← I.j.hom.map_vacuum,z,map_zero]
  by_cases t : K = ⊥
  · exact Or.inl t
  obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot t
  have nz : I.j.f x ≠ 0 := fun e => ne (I.j.inj (e.trans (map_zero _).symm))
  have h : part g ((1:ℂ)*1) ≤ K.map I.j.f := by
    refine phase_span simple pos per one_ne_zero one_ne_zero (one_pow n) (fixed.mpr (I.fx x)) nz _ ?_
    intro y hy k
    obtain ⟨v,rfl⟩ := (I.range _).mp (fixed.mp hy)
    exact ⟨_,ideal v x k m,I.j.hom.map_smul _ _ _⟩
  rw [one_mul] at h
  refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
  obtain ⟨v,u,e⟩ := h (fixed.mpr (I.fx y))
  exact I.j.inj e ▸ u

theorem restrict (I : FixedCopy R g) (m : ℕ) (J : FixedCopy W (g^m)) :
    ∃ t : Aut W, t^m = 1 ∧ Nonempty (FixedCopy R t) := by
  let k := (Canonical.ZhuTest.asInclusion g).comp J.j
  have commute (u : Aut V) (h : Commute u (g^m)) (x) :
      (g^m) (u (J.j.f x)) = u (J.j.f x) := by
    rw [← Aut.mul_apply,← h.eq,Aut.mul_apply,J.fx]
  have c : Commute g (g^m) := (Commute.refl g).pow_right m
  have inside (x) : k.f x ∈ LinearMap.range J.j.f := (J.range _).mp (commute g c x)
  let F := J.j.factor k inside
  have eq (x) : J.j.f (F.f x) = g (J.j.f x) := J.j.factor_apply _ inside x
  have onto : Function.Surjective F.f := by
    intro x
    obtain ⟨y,e⟩ := (J.range _).mp (commute g⁻¹ c.inv_left x)
    exact ⟨y,J.j.inj (by rw [eq,e,← Aut.mul_apply,mul_inv_cancel,Aut.one_apply])⟩
  let t : Aut W :=
    { toLinearEquiv := LinearEquiv.ofBijective F.f ⟨F.inj,onto⟩
      map_vacuum := F.hom.map_vacuum
      map_smul' := F.hom.map_smul
      map_omega := F.conformal }
  have pow (d : ℕ) (x) : J.j.f ((t^d) x) = (g^d) (J.j.f x) := by
    induction d with
    | zero => simp [Aut.one_apply]
    | succ d ih =>
      rw [pow_succ',pow_succ' g,Aut.mul_apply,Aut.mul_apply]
      exact (eq _).trans (congrArg g.toLinearEquiv ih)
  have inc (x) : I.j.f x ∈ LinearMap.range J.j.f :=
    (J.range _).mp (by simpa using power (fixed.mpr (I.fx x)) m)
  refine ⟨t,?_,⟨J.j.factor I.j inc,fun x => ⟨?_,?_⟩⟩⟩
  · apply Aut.ext
    apply LinearEquiv.ext
    intro x
    exact J.j.inj (by rw [pow,J.fx,Aut.one_apply])
  · intro h
    obtain ⟨u,e⟩ := (I.range _).mp ((eq x).symm.trans (congrArg J.j.f h))
    exact ⟨u,J.j.inj ((J.j.factor_apply _ inc u).trans e)⟩
  · rintro ⟨u,rfl⟩
    apply J.j.inj
    exact (eq _).trans (by rw [J.j.factor_apply,I.fx])

#print axioms simple_copy
#print axioms restrict
end MonsterRoute.CyclicFinite
