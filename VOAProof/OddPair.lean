import DoubleCover
import VOA.Moonshine.SigmaExistGeneric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! One eigenvector in one finite weight suffices to compare the two
pairings on the entire odd sector. Single-mode spanning propagates
the equality, including through all higher weights. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}

open VOA.Moonshine.SigmaExist

def slice (g : Aut V) (d : ℤ) : Submodule ℂ A where
  carrier := {x | x ∈ V.grading d ∧ g x = -x}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := fun hx hy => ⟨Submodule.add_mem _ hx.1 hy.1,by rw [map_add,hx.2,hy.2,neg_add]⟩
  smul_mem' := fun t x hx => ⟨Submodule.smul_mem _ t hx.1,by rw [map_smul,hx.2,smul_neg]⟩

theorem slice_exists (hg : g^2 = 1) (ne : g ≠ 1) : ∃ d, Nontrivial (slice g d) := by
  by_contra no
  apply ne
  apply Aut.ext
  apply LinearEquiv.ext
  intro x
  change g x = x
  refine by_grade V (fun y => g y = y) ?_ (fun a b ha hb => by rw [map_add,ha,hb]) x
  intro d y hy
  have t : neg g y = 0 := by
    by_contra nz
    exact no ⟨d,⟨⟨⟨neg g y,neg_grade _ hy,anti hg y⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩⟩
  have e := split g y
  rw [t,add_zero] at e
  exact e ▸ fixed hg y

theorem pencil {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (p q : U →ₗ[ℂ] Dual ℂ U) (inj : Function.Injective p) :
    ∃ c : ℂ, ∃ x, x ≠ 0 ∧ q x = c • p x := by
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℂ U = finrank ℂ (Dual ℂ U) from Subspace.dual_finrank_eq.symm)).mp inj
  let e := LinearEquiv.ofBijective p ⟨inj,sur⟩
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (e.symm.toLinearMap.comp q)
  obtain ⟨x,hx,nz⟩ := hc.exists_hasEigenvector
  have eq : e.symm (q x) = c • x := End.mem_eigenspace_iff.mp hx
  exact ⟨c,x,nz,by change q x = c • e x; rw [← map_smul,← eq,e.apply_symm_apply]⟩

theorem odd_span (simple : V.IsSimple) (hg : g^2 = 1)
    (S : Submodule ℂ A) (closed : ∀ u, g u = u → ∀ n x, x ∈ S → V.smul u n x ∈ S)
    {x} (hx : g x = -x) (nz : x ≠ 0) (mem : x ∈ S) {y} (hy : g y = -y) : y ∈ S := by
  let U := modeSpan (adjointWeakModule V) {x}
  have top : U = ⊤ := by
    refine (simple.2 U (fun u v n hv => act_mem_modeSpan _ _ u n hv)).resolve_left ?_
    intro h
    have m : x ∈ U := subset_modeSpan _ _ rfl
    rw [h,Submodule.mem_bot] at m
    exact nz m
  have proj : U ≤ S.comap (neg g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,n,t,ht,rfl⟩
    obtain rfl : t = x := ht
    change neg g (V.smul u n t) ∈ S
    have e : neg g (V.smul u n t) = V.smul (pos g u) n t := by
      change V.smul u n t - (2:ℂ)⁻¹ • (V.smul u n t + g (V.smul u n t)) =
        V.smul ((2:ℂ)⁻¹ • (u + g u)) n t
      rw [g.map_smul',hx,← neg_one_smul ℂ t,V.smul_smul_right,V.smul_smul_left,V.smul_add_left]
      module
    rw [e]
    exact closed _ (fixed hg _) _ _ mem
  have t : neg g y ∈ S := proj (show y ∈ U by rw [top]; trivial)
  rwa [neg_eq hy] at t

namespace Match
variable (F : Match g z) {P : InvariantForm V} {Q : InvariantForm W}

theorem odd_image {x} (h : g x = -x) : z (F.f x) = -(F.f x) := by
  rw [← F.parity,h,map_neg]

theorem even_image {x} (h : g x = x) : z (F.f x) = F.f x := by
  rw [← F.parity,h]

theorem test_slice (hg : g^2 = 1) (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)
    {d} (x : slice g d) (c : ℂ)
    (h : ∀ y : slice g d, Q.form (F.f x.val) (F.f y.val) = c * P.form x.val y.val) :
    x.val ∈ F.agree P Q c := by
  intro y
  refine by_grade V (fun t => Q.form (F.f x.val) (F.f t) = c * P.form x.val t) ?_
    (fun a b ha hb => by rw [map_add,map_add,map_add,ha,hb,mul_add]) y
  intro k t ht
  by_cases e : d = k
  · subst k
    have a := h ⟨neg g t,neg_grade g ht,anti hg t⟩
    rw [← split g t,map_add,map_add,map_add,
      cross' hq (F.odd_image x.property.2) (F.even_image (fixed hg t)),
      cross' hp x.property.2 (fixed hg t),zero_add,zero_add]
    exact a
  · rw [P.orthogonal_of_ne e x.property.1 ht,Q.orthogonal_of_ne e (F.grade x.property.1)
      (F.grade ht),mul_zero]

theorem odd_scalar (simple : V.IsSimple) (hg : g^2 = 1) (ne : g ≠ 1)
    (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)
    (rp : P.leftRadical = ⊥) (rq : Q.leftRadical = ⊥) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, g x = -x → x ∈ F.agree P Q c := by
  obtain ⟨d,nt⟩ := slice_exists hg ne
  let := V.finrank d
  let := Submodule.finiteDimensional_of_le (show slice g d ≤ V.grading d from fun _ h => h.1)
  let s := (slice g d).subtype
  let t := F.f.toLinearMap.comp s
  let p := P.form.compl₁₂ s s
  let q := Q.form.compl₁₂ t t
  have inj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have r := (self g).test_slice hg hp hp x 0 (fun y => by
      change P.form (g x.val) (g y.val) = _
      rw [invariant hp,zero_mul]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y)
    have m : x.val ∈ P.leftRadical := by
      apply InvariantForm.mem_leftRadical.mpr
      apply LinearMap.ext
      intro y
      have v : P.form (g x.val) (g y) = 0 * P.form x.val y := r y
      rw [invariant hp,zero_mul] at v
      exact v
    rw [rp,Submodule.mem_bot] at m
    exact Subtype.ext m
  obtain ⟨c,x,nz,eq⟩ := pencil p q inj
  have m := F.test_slice hg hp hq x c (fun y => LinearMap.congr_fun eq y)
  have nx : x.val ≠ 0 := fun h => nz (Subtype.ext h)
  refine ⟨c,?_,fun y hy => odd_span simple hg _ (fun _ hu n _ hx =>
    F.agree_act hg hp hq hx hu n) x.property.2 nx m hy⟩
  intro zero
  have v : F.f x.val ∈ Q.leftRadical := by
    apply InvariantForm.mem_leftRadical.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨b,rfl⟩ := F.f.surjective y
    exact (m b).trans (by rw [zero,zero_mul]; rfl)
  rw [rq,Submodule.mem_bot] at v
  exact nx (F.f.injective (v.trans (map_zero F.f).symm))

end Match
#print axioms Match.odd_scalar
end MonsterRoute.DoubleCover
