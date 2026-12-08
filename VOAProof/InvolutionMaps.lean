import Extension
import VOA.Moonshine.SigmaExistGeneric

/-! Rigidity of maps for an involution when the target has no currents.
A single nonzero odd current generates the source by single modes.
Every intertwiner vanishes on its odd part and is scalar on the fixed part. -/
namespace MonsterRoute
open VOA VOA.Moonshine.SigmaExist
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} (e : ExtendsFixed g W) (f : A →ₗ[ℂ] B)
  (hf : ∀ u n x, f (V.smul u.val n x) = W.smul (e.f u) n (f x))
include hf

theorem intertwines_grade {k : ℤ} {x : A} (hx : x ∈ V.grading k) : f x ∈ W.grading k := by
  let w := (orbifoldVOA (Subgroup.zpowers g)).conformalVector
  have eq : f (V.L 0 x) = W.L 0 (f x) := by
    have h := hf w 1 x
    rw [show e.f w = W.conformalVector from e.conformal] at h
    exact h
  rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff,← eq,
      V.L_zero_grading _ hx,map_smul]

theorem involution_map (simple : V.IsSimple) (curr : V.grading 1 ≠ ⊥)
    (quiet : W.grading 1 = ⊥) (sq : g * g = 1) :
    ∃ c : ℂ, (∀ x, f (g x) = f x) ∧
      (∀ u, f u.val = c • e.f u) ∧ ∀ x, f x ∈ LinearMap.range e.f := by
  have gg (x) : g (g x) = x := congrArg (fun t : Aut V => t x) sq
  have fix (x) := fixed_mem g (show g (x + g x) = x + g x by rw [map_add,gg,add_comm])
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot curr
  have fa := intertwines_grade e f hf ha
  rw [quiet,Submodule.mem_bot] at fa
  have ga := order_two_negates e quiet sq ha
  let S := modeSpan (adjointWeakModule V) {a}
  have top : S = ⊤ := by
    refine (simple.2 S (fun u v n hv => act_mem_modeSpan _ _ u n hv)).resolve_left ?_
    intro z
    have m : a ∈ S := subset_modeSpan _ _ rfl
    rw [z,Submodule.mem_bot] at m
    exact ne m
  have inv (x) : f (g x) = f x := by
    have m : x ∈ S := top.symm ▸ Submodule.mem_top
    unfold S modeSpan at m
    induction m using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,n,t,ht,rfl⟩ := hy
      have et : t = a := ht
      subst t
      change f (g (V.smul u n a)) = f (V.smul u n a)
      have h := hf ⟨u + g u,fix u⟩ n a
      change f (V.smul (u + g u) n a) = _ at h
      rw [PreVertexAlgebra.smul_add_left,map_add,fa,PreVertexAlgebra.smul_zero_right] at h
      rw [g.map_smul',ga]
      change f (mode (V.Y (g u)) n (-a)) = _
      rw [map_neg,map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm
    | zero => simp
    | add _ _ _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
    | smul _ _ _ ih => rw [map_smul,map_smul,map_smul,ih]
  have m := intertwines_grade e f hf V.vacuum_mem
  rw [W.vacuum_grade,Submodule.mem_span_singleton] at m
  obtain ⟨c,hc⟩ := m
  have scalar (u : (orbifold (Subgroup.zpowers g)).carrier) : f u.val = c • e.f u := by
    have h := hf u (-1) V.vacuum
    rw [← hc,PreVertexAlgebra.smul_smul_right] at h
    exact (congrArg f (V.creation u.val).1.symm).trans
      (h.trans (congrArg (c • ·) (W.creation (e.f u)).1))
  refine ⟨c,inv,scalar,fun x => ?_⟩
  have eq := scalar ⟨x + g x,fix x⟩
  change f (x + g x) = _ at eq
  rw [map_add,inv,← two_smul ℂ] at eq
  have hm : (2:ℂ) • f x ∈ LinearMap.range e.f :=
    ⟨c • ⟨x + g x,fix x⟩,(map_smul e.f _ _).trans eq.symm⟩
  simpa only [inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)] using
    (LinearMap.range e.f).smul_mem (2:ℂ)⁻¹ hm

#print axioms involution_map
end MonsterRoute
