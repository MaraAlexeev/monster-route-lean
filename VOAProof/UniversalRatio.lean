import RowIsolation
import SeriesReading

/-! A universal_ratio from linear equations over a domain. It works after
specialization to any algebra. No division after specialization is
needed, even if one or both coefficients happen to vanish there. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open Module

structure Rule (E R : Type) where
  base : E
  len : ℕ
  vector : ℕ → E
  scalar : ℕ → R

variable {E R B ι : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [CommRing B] [Algebra ℂ B] [Fintype ι] (b : Basis ι ℂ E)

def obeys (P : Set (Rule E R)) (f : R →ₐ[ℂ] B) (L : E →ₗ[ℂ] B) :=
  ∀ r ∈ P, L r.base + ∑ j ∈ range r.len, f (r.scalar j) * L (r.vector j) = 0

def coords (u : E) (i : ι) : R := algebraMap ℂ R (b.repr u i)

def encode (r : Rule E R) : ι → R :=
  coords b r.base + ∑ j ∈ range r.len, r.scalar j • coords b (r.vector j)

def readRow (f : R →ₐ[ℂ] B) (L : E →ₗ[ℂ] B) (v : ι → R) :=
  ∑ i, f (v i) * L (b i)

variable (f : R →ₐ[ℂ] B) (L : E →ₗ[ℂ] B)

theorem read_coords (u : E) : readRow b f L (coords b u) = L u := by
  have h := congrArg L (b.sum_repr u)
  simpa only [readRow,coords,AlgHom.commutes,map_sum,map_smul,Algebra.smul_def] using h

theorem read_add (x y) : readRow b f L (x+y) = readRow b f L x + readRow b f L y := by
  simp only [readRow,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem read_scale (c : R) (x) : readRow b f L (c • x) = f c * readRow b f L x := by
  simp only [readRow,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

theorem read_encode (r : Rule E R) :
    readRow b f L (encode b r) =
      L r.base + ∑ j ∈ range r.len, f (r.scalar j) * L (r.vector j) := by
  rw [encode,read_add,read_coords]
  congr 1
  simp_rw [← read_coords b f L (r.vector _),← read_scale]
  simp only [readRow,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem read_span {P : Set (Rule E R)} (h : obeys P f L) {v}
    (mem : v ∈ Submodule.span R (encode b '' P)) : readRow b f L v = 0 := by
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    rw [read_encode,h r hr]
  | zero => simp [readRow]
  | add _ _ _ _ a c => rw [read_add,a,c,add_zero]
  | smul _ _ _ a => rw [read_scale,a,mul_zero]

include b in
theorem universal_ratio [IsDomain R] (P : Set (Rule E R)) (vac u : E)
    (detect : ∀ l : E →ₗ[ℂ] R, l vac = 0 → obeys P (AlgHom.id ℂ R) l → l = 0) :
    ∃ T ⊆ P, T.Finite ∧ ∃ d c : R, d ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (f : R →ₐ[ℂ] B) (L : E →ₗ[ℂ] B), obeys T f L → f d * L u = f c * L vac := by
  classical
  have test (w : ι → R) (v : coords b vac ⬝ᵥ w = 0)
      (h : ∀ r ∈ encode b '' P, r ⬝ᵥ w = 0) : w = 0 := by
    let l := b.constr ℂ w
    have eq (x) : x ⬝ᵥ w = readRow b (AlgHom.id ℂ R) l x := by
      simp [dotProduct,readRow,l]
    have z := detect l (by rwa [eq,read_coords] at v) (by
      intro r hr
      rw [← read_encode b,← eq]
      exact h _ ⟨r,hr,rfl⟩)
    funext i
    simpa [l] using LinearMap.congr_fun z (b i)
  obtain ⟨d,c,nz,mem⟩ := eliminate _ _ (coords b u) test
  obtain ⟨s,sub,h⟩ := Submodule.mem_span_finite_of_mem_span mem
  obtain ⟨T,inc,fin,eq⟩ := s.finite_toSet.exists_subset_finite_image_eq sub
  rw [← eq] at h
  refine ⟨T,inc,fin,d,c,nz,?_⟩
  intro B _ _ f L ok
  have t := read_span b f L ok h
  rw [sub_eq_add_neg,← neg_smul,read_add,read_scale,read_scale,read_coords,read_coords,
    map_neg,neg_mul,← sub_eq_add_neg] at t
  exact sub_eq_zero.mp t

#print axioms universal_ratio
end MonsterRoute.Heat
