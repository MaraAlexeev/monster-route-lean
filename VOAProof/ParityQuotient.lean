import OddFunctional
import VOA.Modules.FiniteGenerationProof

/-! Quotient by negative modes of fixed states, with either parity
allowed on the right. It is graded and stable under translation. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

local notation "D" => V.toPreVertexAlgebra.T

structure Pair (g : Aut V) where
  sq : ∀ x, g (g x) = x
  a : A
  b : A
  oddA : g a = -a
  oddB : g b = -b
  top : V.smul a 1 b = V.vacuum
  above : ∀ i, 1 < i → V.smul a i b = 0

/-- Only the vanishing of the odd functionals is used downstream. -/
structure Control (g : Aut V) : Prop where
  sq : ∀ x, g (g x) = x
  van : ∀ (f : A →ₗ[ℂ] ℂ), Test g f → ∀ v, g v = -v → f v = 0

theorem Pair.controls (p : Pair g) : Control g :=
  ⟨p.sq,fun _ h v odd => h.jacobi p.a v p.b p.oddA odd p.oddB p.top p.above⟩

theorem by_grade (V : VertexOperatorAlgebra A) (P : A → Prop)
    (hom : ∀ n, ∀ x ∈ V.grading n, P x)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (x : A) : P x := by
  have h : x ∈ ⨆ n, V.grading n := by rw [V.isInternal.submodule_iSup_eq_top]; trivial
  induction h using Submodule.iSup_induction' with
  | mem n x hx => exact hom n x hx
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

def rel (g : Aut V) : Submodule ℂ A :=
  Submodule.span ℂ {v | ∃ (a b : A) (p q i : ℤ), a ∈ V.grading p ∧ b ∈ V.grading q ∧
    g a = a ∧ i ≤ -2 ∧ v = V.smul a i b}

theorem rel_mode (sq : ∀ x, g (g x) = x) (a : A) (fix : g a = a) (b : A)
    (i : ℤ) (lo : i ≤ -2) : V.smul a i b ∈ rel g := by
  suffices ∀ x, V.smul (x + g x) i b ∈ rel g by
    have t := this a
    rw [fix,← two_smul ℂ,PreVertexAlgebra.smul_smul_left] at t
    simpa only [inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)] using (rel g).smul_mem (2:ℂ)⁻¹ t
  intro x
  induction x using by_grade V with
  | zero => simp [PreVertexAlgebra.smul_zero_left]
  | add _ _ m n =>
    rw [map_add,add_add_add_comm,PreVertexAlgebra.smul_add_left]
    exact (rel g).add_mem m n
  | hom p x hx =>
    induction b using by_grade V with
    | zero => rw [PreVertexAlgebra.smul_zero_right]; exact (rel g).zero_mem
    | add _ _ m n => rw [PreVertexAlgebra.smul_add_right]; exact (rel g).add_mem m n
    | hom q y hy => exact Submodule.subset_span ⟨_,_,p,q,i,
        (V.grading p).add_mem hx (g.map_grading hx),hy,by rw [map_add,sq,add_comm],lo,rfl⟩

theorem project_rel {v} (hv : v ∈ rel g) (n : ℤ) : piHom V n v ∈ rel g := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact (rel g).add_mem a b
  | smul c _ _ a => rw [map_smul]; exact (rel g).smul_mem c a
  | mem _ h =>
    obtain ⟨a,b,p,q,i,ha,hb,fix,lo,rfl⟩ := h
    have m := V.smul_mem_grading ha hb i
    by_cases e : p+q-i-1 = n
    · subst n
      rw [piHom_of_mem V m]
      exact Submodule.subset_span ⟨a,b,p,q,i,ha,hb,fix,lo,rfl⟩
    rw [piHom_of_mem_ne V e m]
    exact (rel g).zero_mem

theorem move_D (a b : A) (i : ℤ) :
    D (V.smul a i b) = V.smul (D a) i b + V.smul a i (D b) := by
  have t := MonsterRoute.Canonical.ModuleVacuum.commute (adjointWeakModule V)
    V.conformalVector a i b
  rw [T_eq_Lneg1]
  exact sub_eq_iff_eq_add.mp t

theorem aut_D (g : Aut V) (x) : g (D x) = D (g x) := by
  rw [PreVertexAlgebra.T_apply,g.map_smul',g.map_vacuum]; rfl

theorem D_rel {v} (hv : v ∈ rel g) : D v ∈ rel g := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact (rel g).add_mem a b
  | smul c _ _ a => rw [map_smul]; exact (rel g).smul_mem c a
  | mem _ h =>
    obtain ⟨a,b,p,q,i,ha,hb,fix,lo,rfl⟩ := h
    rw [move_D]
    exact (rel g).add_mem
      (Submodule.subset_span ⟨_,b,_,q,i,V.T_mem_grading ha,hb,by rw [aut_D,fix],lo,rfl⟩)
      (Submodule.subset_span ⟨a,_,p,_,i,ha,V.T_mem_grading hb,fix,lo,rfl⟩)

theorem project_D (n : ℤ) (x : A) :
    piHom V n (D x) = D (piHom V (n-1) x) := by
  induction x using by_grade V with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | hom k x hx =>
    by_cases e : k = n-1
    · subst k
      rw [piHom_of_mem V hx,piHom_of_mem V (show D x ∈ V.grading n from
        by simpa using V.T_mem_grading hx)]
    rw [piHom_of_mem_ne V e hx,piHom_of_mem_ne V (by omega) (V.T_mem_grading hx),map_zero]

theorem bounded (V : VertexOperatorAlgebra A) (x : A) :
    ∃ N : ℕ, ∀ k : ℤ, (k < -(N:ℤ) ∨ (N:ℤ) < k) → piHom V k x = 0 := by
  induction x using by_grade V with
  | zero => exact ⟨0,by simp⟩
  | add _ _ a b =>
    obtain ⟨m,h⟩ := a
    obtain ⟨n,t⟩ := b
    exact ⟨max m n,fun k e => by rw [map_add,h k (by omega),t k (by omega),add_zero]⟩
  | hom n x hx => exact ⟨n.natAbs,fun k e => piHom_of_mem_ne V (by omega) hx⟩

theorem coboundary_of_control (p : Control g) {v} (odd : g v = -v) :
    ∃ w, v + w - D w ∈ rel g := by
  let S := rel g ⊔ LinearMap.range (D - LinearMap.id)
  have m : v ∈ S := by
    by_contra nv
    have ne : S.mkQ v ≠ 0 := by simpa using nv
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ ne
    let f := l.comp S.mkQ
    have kill (x) (hx : x ∈ S) : f x = 0 := by
      change l (S.mkQ x) = 0
      rw [show S.mkQ x = 0 from (by simpa using hx),map_zero]
    have h : Test g f := by
      constructor
      · intro x
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact kill _ (Submodule.mem_sup_right ⟨x,rfl⟩)
      · exact fun b hb a i hi => kill _ (Submodule.mem_sup_left (rel_mode p.sq b hb a i hi))
    exact one_ne_zero (hl.symm.trans (p.van _ h v odd))
  obtain ⟨x,hx,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  exact ⟨w,by rw [LinearMap.sub_apply,LinearMap.id_apply,show x + (D w - w) + w - D w = x by abel]; exact hx⟩

theorem coboundary (p : Pair g) {v} (odd : g v = -v) :
    ∃ w, v + w - D w ∈ rel g :=
  coboundary_of_control p.controls odd

end MonsterRoute.Parity
