import InsertedWard
import HolomorphicZhu
import SideSeries
import DiskSeries
import WindowEquations

/-! The identity twist with a symmetry inserted gives the ordinary
twining trace. The same level rotation lemma applies to both. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

variable (sr : StronglyRational V)

def ordinary : Sample (1 : Aut V) 1 where
  carrier := A
  twist := (adjointModule V).toTwisted
  simple := fun S h => sr.simple.2 S (fun u x k hx => h u k x hx)
  w := 0
  low := by
    intro v hv
    obtain ⟨k,rfl⟩ := adj_low V v hv
    simp
  x := V.vacuum
  mem := by
    change V.vacuum ∈ adjWeight V 0
    simpa only [Int.cast_zero] using
      (show V.vacuum ∈ adjWeight V ((0:ℤ):ℂ) from by
        rw [adjWeight_cast]; exact V.vacuum_mem)
  ne := sr.toStronglyFinite.vacuum_ne_zero

theorem ordinary_piece (k : ℤ) : piece (ordinary sr) k = V.grading k := by
  change adjWeight V (0 + k / (1:ℕ)) = _
  simp only [Nat.cast_one,div_one,zero_add,adjWeight_cast]

def insertAut (h : Aut V) : Insertion (ordinary sr) where
  op := h.toLinearEquiv.toLinearMap
  graded := by
    intro k x hx
    rw [ordinary_piece] at hx ⊢
    exact h.map_grading hx

theorem aut_phase {h : Aut V} {u : A} {a : ℂ} (e : h u = a • u) :
    phaseOn (ordinary sr) (insertAut sr h) u a := by
  intro i x
  change h (V.smul u i x) = a • V.smul u i (h x)
  refine (h.map_smul' u i x).trans ?_
  rw [e,V.smul_smul_left]

#print axioms aut_phase
end MonsterRoute.Heat.Twining
end

/-! Winding phases have modulus one, so the same absolutely
convergent series control the scalar coefficients with insertions. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open PowerSeries Offset
set_option maxHeartbeats 1100000

theorem rotate_sum {ι : Type} {f c : ι → ℂ} (hf : Summable f) (hc : ∀ i, ‖c i‖ = 1) :
    Summable (fun i => c i * f i) :=
  Summable.of_norm_bounded hf.norm (fun i => by rw [norm_mul,hc,one_mul])

variable {N : ℕ} {a : ℂ}

def wind (s : Side N) (a ε : ℂ) (m : ℕ) (x : ℝ) (p : ℕ × ℕ) : ℂ :=
  (a^(p.2+1) * weight s ε m p.1) * nome N x ^ delay s.d p

theorem wind_sum (s : Side N) (pn : 0 < N) (unit : ‖a‖ = 1) (ε : ℂ) (m : ℕ)
    {x : ℝ} (hx : 0 < x) : Summable (wind s a ε m x) := by
  have h := (term_sum s.pos hx (m+1)).add ((term_sum s.pos hx m).mul_left (1-s.b))
  have t := (Complex.ofRealCLM.hasSum h.hasSum).summable.mul_left (ε^m / m.factorial)
  have u := rotate_sum t (c := fun p => a^(p.2+1)) (fun p => by rw [norm_pow,unit,one_pow])
  refine u.congr ?_
  rintro ⟨n,l⟩
  simp only [wind,weight,s.geometric pn,Complex.ofRealCLM_apply,Function.uncurry_apply_pair,
    term]
  push_cast
  rw [mul_pow]
  ring

def side (s : Side N) (pn : 0 < N) (unit : ‖a‖ = 1) (ε : ℂ) (m : ℕ) : disk N :=
  ⟨repeats s.d a (weight s ε m),fun _ hx => ⟨_,repeats_reads s.large a _ _ _
    (wind_sum s pn unit ε m hx).hasSum⟩⟩

def coeffAt (r : Fin N) (unit : ‖a‖ = 1) (m : ℕ) : disk N :=
  side (left r) r.pos unit (-1) m +
    side (right r) r.pos (a := a⁻¹) (by rw [norm_inv,unit,inv_one]) 1 m

theorem starts_zero (r : Fin N) (unit : ‖a‖ = 1) (m : ℕ) :
    constantCoeff (coeffAt r unit m).val = 0 := by
  have h (s : Side N) (b : ℂ) (f : ℕ → ℂ) : constantCoeff (repeats s.d b f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,repeats,coeff_mk]
    simp [box]
  change constantCoeff (repeats _ _ _ + repeats _ _ _) = _
  rw [map_add,h (left r),h (right r),add_zero]

#print axioms wind_sum
#print axioms starts_zero
end MonsterRoute.Heat.Twining
end

/-! Projecting onto the eigenspaces of the insertion preserves
ordinary grades. Consequently ordinary Zhu circles on phase vectors
already span the required relations at zero temperature. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

theorem integral_circle (u v : A) {p K : ℕ} (le : p+1 ≤ K) :
    circle V u v (-2) p K = Pres V p u v 0 := by
  have h (i : ℕ) : cbz (p:ℤ) i = cbinom (p:ℂ) i := by
    rw [cbz_apply_nonneg _ (by positivity),Int.toNat_natCast]
    change cbinom ((p:ℤ):ℂ) i = _
    rw [Int.cast_natCast]
  rw [circle,Pres]
  simp only [Nat.cast_zero,add_zero,sub_zero,show ∀ i : ℤ, i-2 = -2+i by intro i; ring,← h]
  exact (Finset.sum_subset (Finset.range_mono le) (fun i _ hi => by
    rw [cbz_eq_zero_of_lt (by omega) (by simp only [mem_range] at hi; omega),zero_smul])).symm

theorem phase_unit (pos : 0 < N) (j : ℕ) : ‖Fractional.root N ^ j‖ = 1 := by
  rw [norm_pow,(primitive pos).norm'_eq_one pos.ne',one_pow]

theorem span_ordinary (pos : 0 < N) (per : g^N = 1) (S : Submodule ℂ A)
    (vac : V.vacuum ∈ S)
    (each : ∀ (p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
      ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
        Pres V p u v 0 ∈ S) :
    circles V D ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨p,q,u,v,hp,hq,le,hu,hv,rfl⟩)
  · exact vac
  let f : A →ₗ[ℂ] A :=
    { toFun := fun x => Pres V p (piHom V p x) v 0
      map_add' := by
        intro x y
        simp only [Pres,map_add,PreVertexAlgebra.smul_add_left,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pres,map_smul,PreVertexAlgebra.smul_smul_left,RingHom.id_apply,Finset.smul_sum]
        exact sum_congr rfl fun _ _ => smul_comm _ _ _ }
  have top := Fractional.split pos per (S.comap f) (by
    intro j x hx
    apply each p q hp hq le _ (piHom_mem _ _ _) _ hv j
    rw [← phase_eq,mem] at hx ⊢
    rw [Aut.map_piHom,hx,map_smul])
  have t : Pres V p (piHom V p u) v 0 ∈ S := (show u ∈ S.comap f by rw [top]; trivial)
  rwa [piHom_of_mem V hu] at t

#print axioms span_ordinary
end MonsterRoute.Heat.Twining
end

/-! At the origin the extra terms have zero constant coefficient.
Inducting on the coefficient leaves ordinary Zhu circles at each step. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

variable (P : A →ₗ[ℂ] gradeLE V D) (g : Aut V) (pos : 0 < N)
local notation "E" => gradeLE V D

def rows : Set (Rule E (disk 1)) := {e |
  ∃ (p : ℕ) (q : ℤ) (u v : A) (j : ℕ),
    0 < p ∧ 0 ≤ q ∧ (p:ℤ)+q+1 ≤ D ∧ u ∈ V.grading p ∧ v ∈ V.grading q ∧
    u ∈ g.twistedEigenspace N j ∧
    e = ⟨P (Pres V p u v 0),width D,fun m => P (sqMode V m u v),
      coeffAt (0 : Fin 1) (phase_unit pos j)⟩}

theorem delay_zero {d w : Series} {k : ℕ} (start : constantCoeff d = 0)
    (prev : ∀ j < k, coeff j w = 0) : coeff k (d*w) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  change coeff i d * coeff j w = 0
  have eq : i+j=k := mem_antidiagonal.mp h
  by_cases e : i = 0
  · rw [e,coeff_zero_eq_constantCoeff_apply,start,zero_mul]
  rw [prev j (by omega),mul_zero]

theorem detects (per : g^N = 1) (inv : retracts V P) (cover : E ≤ circles V D)
    (l : E →ₗ[ℂ] disk 1) (vac : l (P V.vacuum) = 0)
    (sol : obeys (rows P g pos) (AlgHom.id ℂ (disk 1)) l) : l = 0 := by
  have z (k : ℕ) (x : E) : coeff k (l x).val = 0 := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      let f := (coeff (R := ℂ) k).comp ((disk 1).val.toLinearMap.comp (l.comp P))
      have span : circles V D ≤ LinearMap.ker f := by
        apply span_ordinary pos per
        · rw [LinearMap.mem_ker]
          change coeff k (l (P V.vacuum)).val = 0
          rw [vac]; exact map_zero _
        intro p q hp hq le u hu v hv j ph
        have t := congrArg (disk 1).val (sol _ ⟨p,q,u,v,j,hp,hq,le,hu,hv,ph,rfl⟩)
        rw [map_add,map_sum,map_zero] at t
        simp only [map_mul] at t
        have h := congrArg (PowerSeries.coeff k) t
        rw [map_add,map_sum,map_zero,sum_eq_zero,add_zero] at h
        · exact h
        · intro m _
          exact delay_zero (starts_zero _ _ _) (fun i hi => ih i hi _)
      have t : coeff k (l (P x)).val = 0 := span (cover x.property)
      rwa [inv x] at t
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply PowerSeries.ext
  intro k
  exact (z k x).trans (map_zero _).symm

theorem ratio (per : g^N = 1) (inv : retracts V P) (cover : E ≤ circles V D) (u : E) :
    ∃ T ⊆ rows P g pos, T.Finite ∧ ∃ d c : disk 1, d ≠ 0 ∧ ∀ (B : Type) [CommRing B]
      [Algebra ℂ B] (f : disk 1 →ₐ[ℂ] B) (L : E →ₗ[ℂ] B), obeys T f L →
      f d * L u = f c * L (P V.vacuum) := by
  classical
  have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr (by simpa using small_fg V (D+1))
  exact universal_ratio (Module.finBasis ℂ E) _ _ _ (detects P g pos per inv cover)

#print axioms ratio
end MonsterRoute.Heat.Twining
end
