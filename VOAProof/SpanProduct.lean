import CuspProduct
import FullWindow

/-! From limiting products on phase vectors to the entire window. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

open MonsterRoute.Fractional MonsterRoute.Products

theorem head_zero {u} (hu : u ∈ V.grading 0) : headAt V 0 u = u := by
  have h := head_diff V le_rfl hu
  rw [gradeLE_eq_bot V (by norm_num),Submodule.mem_bot,sub_eq_zero] at h
  exact h.symm

theorem vacuum_product {q : ℤ} {v} (hv : v ∈ V.grading q) (K : ℕ) :
    product V K (headAt V 0 V.vacuum) (headAt V q v) = 0 := by
  have hx := mem_gradeLE_of_mem_grading V le_rfl V.vacuum_mem
  have hy := mem_gradeLE_of_mem_grading V le_rfl hv
  rw [product_apply,← head_product V hx hy,
    show (0:ℤ)+q-(-2)-1 = 0+q+1 by omega,sq_first V V.vacuum_mem hv,
    PreVertexAlgebra.smul_vacuum_left,ite_eq_right (by decide),map_zero,zero_add,
    head_zero V V.vacuum_mem]
  apply Finset.sum_eq_zero
  intro m _
  rw [sqMode_of_mem_grading V V.vacuum_mem]
  change cusp m • vSqZ V V.vacuum 0 m _ = 0
  rw [vSqZ_vacuum_scalar,sqBracketCoeffZ_of_lt _ (by omega),zero_smul,smul_zero]

variable {g : Aut V} {N : ℕ} (pos : 0 < N) (per : g^N = 1)
    (D : ℕ) (S : Submodule ℂ A)
    (ph : ∀ (p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
      ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
        product V (width D) (headAt V p u) (headAt V q v) ∈ S)

include pos per ph
theorem every_head {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (le : p+q+1 ≤ D)
    {u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) :
    product V (width D) (headAt V p u) (headAt V q v) ∈ S := by
  rcases hp.eq_or_lt with e|strict
  · subst p
    rw [V.vacuum_grade,Submodule.mem_span_singleton] at hu
    obtain ⟨c,rfl⟩ := hu
    rw [map_smul,map_smul,LinearMap.smul_apply,vacuum_product V hv,smul_zero]
    exact S.zero_mem
  let f := ((product V (width D)).flip (headAt V q v)).comp ((headAt V p).comp (piHom V p))
  have top := Fractional.split pos per (S.comap f) (by
    intro j x hx
    have e : piHom V p x ∈ g.twistedEigenspace N j := by
      rw [← phase_eq,mem] at hx ⊢
      rw [Aut.map_piHom,hx,map_smul]
    have h := ph p.toNat q (by omega) hq (by omega) _
      (show piHom V p x ∈ V.grading (p.toNat:ℤ) by rw [Int.toNat_of_nonneg hp]; exact piHom_mem _ _ _)
      v hv j e
    rw [Int.toNat_of_nonneg hp] at h
    exact h)
  have h : product V (width D) (headAt V p (piHom V p u)) (headAt V q v) ∈ S :=
    (show u ∈ S.comap f by rw [top]; trivial)
  rwa [piHom_of_mem V hu] at h

theorem span_product (vac : V.vacuum ∈ S) : circles V D ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨p,q,u,v,hp,hq,le,hu,hv,rfl⟩)
  · exact vac
  rw [← product_eq V hp hu hv D le]
  refine heads_span V (S.comap ((product V (width D)).flip v)) p ?_
    (mem_gradeLE_of_mem_grading V le_rfl hu)
  intro i hi ip x hx
  refine heads_span V (S.comap (product V (width D) (headAt V i x))) q ?_
    (mem_gradeLE_of_mem_grading V le_rfl hv)
  intro j hj jq y hy
  exact every_head V pos per D S ph hi hj (by omega) hx hy

#print axioms span_product
end MonsterRoute.Heat
