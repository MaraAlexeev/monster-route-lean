import Propagate

/-! One scalar denominator for all insertions. The intermediate
statement works over every specialization of the scalar ring. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

open Offset
variable {B : Type} [CommRing B] [Algebra ℂ B]

def wardAt (g : Aut V) (N : ℕ) (f : disk N →ₐ[ℂ] B) (L : A →ₗ[ℂ] B) : Prop :=
  ∀ (D p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
    ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
    ∀ r : Fin N, ((r.val:ℤ)+j)%N = 0 →
      L (circle V u v (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2)) +
        ∑ m ∈ range (width D), f (coefficient r m) * L (sqMode V m u v) = 0

theorem ward_window {f : disk N →ₐ[ℂ] B} {L : A →ₗ[ℂ] B} (sol : wardAt g N f L)
    {D : ℕ} (P : A →ₗ[ℂ] gradeLE V D) (inv : retracts V P) :
    obeys (equations V P g N) f (L.comp (gradeLE V D).subtype) := by
  rintro _ ⟨p,q,u,v,j,r,hp,hq,le,hu,hv,phase,hr,rfl⟩
  have a := gradeLE_mono V le (circle_filtered V hu hv
    ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2))
  have b (m : ℕ) : sqMode V m u v ∈ gradeLE V D :=
    gradeLE_mono V (by omega) (sq_filtered V hu hv m (by omega))
  simp only [LinearMap.comp_apply,returns V P inv a,returns V P inv (b _)]
  exact sol D p q hp hq le u hu v hv j phase r hr

def controls (g : Aut V) (d : disk N) (u : A) (c : disk N) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : disk N →ₐ[ℂ] B) (L : A →ₗ[ℂ] B),
    wardAt g N f L → f d * L u = f c * L V.vacuum

def controlled (g : Aut V) (d : disk N) : Submodule ℂ A where
  carrier := {u | ∃ c, controls g d u c}
  zero_mem' := ⟨0,by intro C _ _ f L sol; simp⟩
  add_mem' := by
    rintro u v ⟨a,h⟩ ⟨b,k⟩
    refine ⟨a+b,?_⟩
    intro C _ _ f L sol
    rw [map_add,mul_add,h C f L sol,k C f L sol,map_add,add_mul]
  smul_mem' := by
    rintro a u ⟨b,h⟩
    refine ⟨a • b,?_⟩
    intro C _ _ f L sol
    rw [map_smul,map_smul,mul_smul_comm,h C f L sol,smul_mul_assoc]

theorem enlarge {d : disk N} {u} (h : u ∈ controlled g d) (a : disk N) :
    u ∈ controlled g (d*a) := by
  obtain ⟨b,t⟩ := h
  refine ⟨b*a,?_⟩
  intro C _ _ f L sol
  rw [map_mul,map_mul,mul_right_comm,mul_right_comm (f b),t C f L sol]

theorem controlled_stable (pos : 0 < N) (d : disk N) : stable g N (controlled g d) := by
  intro p q hp hq prev u hu v hv j phase
  obtain ⟨r,hr⟩ := Offset.choose pos j
  let D := (p+q+1 : ℤ).toNat
  have h (m : ℕ) : ∃ c, controls g d (sqMode V m u v) c :=
    prev (gradeLE_mono V (by omega) (sq_filtered V hu hv _ (by omega)))
  choose c hc using h
  let a := ((((p:ℤ)*N+r.val:ℤ):ℂ)/N)
  have t : circle V u v (-2) a (D+2) ∈ controlled g d := by
    refine ⟨-(∑ m ∈ range (width D), coefficient r m * c m),?_⟩
    intro C _ _ f L sol
    have h := eq_neg_of_add_eq_zero_left (sol D p q hp hq (by unfold D; omega) u hu v hv j phase r hr)
    unfold a
    rw [h,mul_neg,map_neg,neg_mul,mul_sum,map_sum,sum_mul]
    congr 1
    refine sum_congr rfl (fun m _ => ?_)
    rw [mul_left_comm,hc m C f L sol,map_mul,mul_assoc]
  simpa using (controlled g d).sub_mem t (prev (lower_tail hu hv a D))

#print axioms controlled_stable
end MonsterRoute.Heat
