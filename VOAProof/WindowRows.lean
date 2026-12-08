import LimitRows
import ScaleHead
import ThermalSeries

/-! Read relations inside a finite window. An arbitrary retraction
lets us rescale on the whole source without choosing a special basis. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

variable {D : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℂ (gradeLE V D))
    (P : A →ₗ[ℂ] (gradeLE V D)) (L : A →ₗ[ℂ] Series) (N : ℕ)
local notation "E" => gradeLE V D
local notation "U" => LinearMap.comp L (Submodule.subtype (gradeLE V D))

def retracts (P : A →ₗ[ℂ] (gradeLE V D)) := ∀ x : E, P x = x

theorem returns (inv : retracts V P) {x} (hx : x ∈ E) : (gradeLE V D).subtype (P x) = x :=
  congrArg Subtype.val (inv ⟨x,hx⟩)

def rescale (x : ℝ) := P.comp ((dilate V x).comp (gradeLE V D).subtype)

def reached : Submodule ℂ A :=
  (limits b U (nome N) (rescale V P)).comap P

theorem reaches (inv : retracts V P) {z : A} (w : ℝ → A)
    (inside : ∀ x, w x ∈ E)
    (row : ∀ x, 0 < x → P (w x) ∈ rows b U (nome N x))
    (lim : ∀ f : A →ₗ[ℂ] ℂ, Tendsto (fun x => f (dilate V x (w x))) (𝓝[>] 0) (𝓝 (f z))) :
    z ∈ reached V b P L N := by
  refine ⟨fun x => P (w x),?_,fun i => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx using row x hx
  simp only [rescale,LinearMap.comp_apply,returns V P inv (inside _)]
  exact lim ((b.coord i).comp P)

theorem reached_all [DecidableEq ι] (inv : retracts V P)
    (le : E ≤ reached V b P L N) : U = 0 := by
  by_contra ne
  apply limits_proper b U (nome N) (rescale V P) ne
  apply top_unique
  intro x _
  have h : P x ∈ limits b U (nome N) (rescale V P) := le x.property
  rwa [inv x] at h

theorem const_row {q : ℂ} {v : E} (h : U v = 0) : v ∈ rows b U q := by
  have t := row_of_sum b U q ({0} : Finset ℕ) (fun _ => v) (fun _ => PowerSeries.C 1)
    (fun _ => 1) (fun _ _ => reads.const q 1) (by simp [h])
  simpa using t

private def first {B : Type} (v : B) (u : ℕ → B) : ℕ → B
  | 0 => v
  | n+1 => u n

theorem sum_row {q : ℂ} {K : ℕ} {v : E} {u : ℕ → E} {a : ℕ → ℂ} {f : ℕ → Series}
    (read : ∀ m, reads q (f m) (a m))
    (rel : U v + ∑ m ∈ range K, f m * U (u m) = 0) :
    v + ∑ m ∈ range K, a m • u m ∈ rows b U q := by
  have h := row_of_sum b U q (range (K+1)) (first v u)
    (first (PowerSeries.C 1) f) (first 1 a) (by
      rintro (_|m) _
      · exact reads.const q 1
      · exact read m) (by simpa [Finset.sum_range_succ',first,add_comm] using rel)
  simpa [Finset.sum_range_succ',first,add_comm] using h

#print axioms reached_all
end MonsterRoute.Heat
