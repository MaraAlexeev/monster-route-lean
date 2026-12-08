import RowSupport
import Extension
import VOA.Modules.PoissonDescent
import VOA.Core.DeformationGraded

/-! For an involution admitting an odd pair with vacuum leading
product at index one, C₂-cofiniteness descends to the fixed algebra.
The two projections are kept unnormalized throughout the argument. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

theorem even_bound_of_control (P : Control g) (finite : C2Cofinite V) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ x ∈ V.grading n, x + g x ∈ rel g := by
  obtain ⟨m,hm⟩ := exists_grading_le_O₂ V finite
  obtain ⟨k,hk⟩ := row_bound_of_control P finite
  refine ⟨m+k.toNat+1,fun n big x hx => ?_⟩
  have h := O₂_inf_grading_le_span_deg V n (show x ∈ O₂ V ⊓ V.grading n from
    ⟨hm n (by omega) hx,hx⟩)
  clear hx
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,add_add_add_comm]; exact (rel g).add_mem a b
  | smul c _ _ a => rw [map_smul,← smul_add]; exact (rel g).smul_mem c a
  | mem _ e =>
    obtain ⟨p,q,a,b,ha,hb,d,rfl⟩ := e
    have pos := rel_mode P.sq (a+g a) (by rw [map_add,P.sq,add_comm]) (b+g b) (-2) le_rfl
    have neg := hk n (by omega) (row g p q (a-g a) (b-g b))
      (Submodule.subset_span ⟨p,q,_,_,(V.grading p).sub_mem ha (g.map_grading ha),
        (V.grading q).sub_mem hb (g.map_grading hb),by rw [map_sub,P.sq,neg_sub],
        by rw [map_sub,P.sq,neg_sub],rfl⟩)
    rw [row,show p+q-n-1 = -2 by omega] at neg
    have u : V.smul (a-g a) (-2) (b-g b) ∈ rel g := by simpa using neg
    rw [g.map_smul']
    apply half_mem
    convert (rel g).add_mem pos u using 1
    simp only [PreVertexAlgebra.smul_add_left,PreVertexAlgebra.smul_add_right,
      Deform.smul_sub_left,Deform.smul_sub_right]
    abel

theorem finite_of_bound (V : VertexOperatorAlgebra A) (N : ℕ)
    (bound : ∀ n : ℤ, N ≤ n → V.grading n ≤ O₂ V) : C2Cofinite V := by
  let S := ⨆ i : Fin N, V.grading i.val
  let _ : ∀ n, FiniteDimensional ℂ (V.grading n) := V.finrank
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  let f := (mk₂ V).comp S.subtype
  apply Module.Finite.of_surjective f
  intro y
  obtain ⟨x,rfl⟩ := mk₂_surjective V y
  change mk₂ V x ∈ LinearMap.range f
  refine by_grade V (fun z => mk₂ V z ∈ LinearMap.range f) ?_ (by simp)
    (fun a b u v => by rw [map_add]; exact (LinearMap.range f).add_mem u v) x
  intro n z hz
  rcases lt_or_ge n 0 with neg|nn
  · rw [V.positivity _ neg,Submodule.mem_bot] at hz
    simp [hz]
  rcases lt_or_ge n N with low|high
  · obtain ⟨i,rfl⟩ : ∃ i : Fin N, n = (i.val : ℤ) := ⟨⟨n.toNat,by omega⟩,by simp [nn]⟩
    exact ⟨⟨z,(le_iSup (fun i : Fin N => V.grading i.val) i) hz⟩,rfl⟩
  · rw [(mk₂_eq_zero_iff V).mpr (bound n high hz)]
    exact (LinearMap.range f).zero_mem

local notation "F" => orbifoldVOA (Subgroup.zpowers g)

theorem project_fixed_of_control (P : Control g) {x} (h : x ∈ rel g) :
    x + g x ∈ (O₂ F).map (orbifold (Subgroup.zpowers g)).carrier.subtype := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,add_add_add_comm]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul,← smul_add]; exact Submodule.smul_mem _ c a
  | mem _ e =>
    obtain ⟨a,b,p,q,i,_,_,fix,lo,rfl⟩ := e
    let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨a,fixed_mem g fix⟩
    let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨b+g b,fixed_mem g (by rw [map_add,P.sq,add_comm])⟩
    refine ⟨(F).smul u i v,smul_le_neg_two_mem_O₂ F u v lo,?_⟩
    change V.smul a i (b+g b) = _
    rw [PreVertexAlgebra.smul_add_right,g.map_smul',fix]

theorem fixed_cofinite_of_control (P : Control g) (finite : C2Cofinite V) : C2Cofinite F := by
  obtain ⟨N,h⟩ := even_bound_of_control P finite
  apply finite_of_bound F N
  intro n big x hx
  have fix : g x.val = x.val := x.property g (Subgroup.mem_zpowers g)
  have a := h n big x.val hx
  rw [fix] at a
  have b := project_fixed_of_control P (half_mem a)
  rw [fix] at b
  obtain ⟨y,hy,eq⟩ := half_mem b
  rwa [← (show y = x from Subtype.ext eq)]

theorem even_bound (P : Pair g) (finite : C2Cofinite V) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ x ∈ V.grading n, x + g x ∈ rel g :=
  even_bound_of_control P.controls finite

theorem project_fixed (P : Pair g) {x} (h : x ∈ rel g) :
    x + g x ∈ (O₂ F).map (orbifold (Subgroup.zpowers g)).carrier.subtype :=
  project_fixed_of_control P.controls h

theorem fixed_cofinite (P : Pair g) (finite : C2Cofinite V) : C2Cofinite F :=
  fixed_cofinite_of_control P.controls finite

#print axioms fixed_cofinite_of_control
#print axioms fixed_cofinite
end MonsterRoute.Parity
