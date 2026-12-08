import UniversalRatio
import InitialRatio

/-! Only finitely many scalar equations of finite length are needed
to recover a normalized constant term. The equations can be solved
in the polynomial ring truncated just beyond the first pivot. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries
abbrev Jet (n : ℕ) := Series ⧸ through n
def truncateAt (n : ℕ) := Ideal.Quotient.mkₐ ℂ (through n)

theorem through_zero {n : ℕ} {f : Series} (h : f ∈ through n) : constantCoeff f = 0 := by
  rw [through,Ideal.mem_span_singleton,X_pow_dvd_iff] at h
  simpa only [coeff_zero_eq_constantCoeff_apply] using h 0 (by omega)

def bottom (n : ℕ) : Jet n →+* ℂ :=
  Ideal.Quotient.lift (through n) constantCoeff (fun _ h => through_zero h)

theorem bottom_mk (n : ℕ) (f : Series) : bottom n (truncateAt n f) = constantCoeff f := rfl

theorem jet_read {d c z v : Series} (nz : d ≠ 0) (unit : constantCoeff v ≠ 0)
    (cross : d*z = c*v) (u w : Jet (initial d))
    (eq : truncateAt (initial d) d * u = truncateAt (initial d) c * w) :
    bottom _ u = reading d c * bottom _ w := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
  apply read_truncated nz unit cross
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,map_mul]
  exact sub_eq_zero.mpr eq

variable {N : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

def short (N n : ℕ) := (truncateAt n).comp (disk N).val

theorem obeys.map {R B C : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] {T : Set (Rule E R)} {f : R →ₐ[ℂ] B} {L : E →ₗ[ℂ] B}
    (h : obeys T f L) (a : B →ₐ[ℂ] C) : obeys T (a.comp f) (a.toLinearMap.comp L) := by
  intro r hr
  simpa only [map_zero,map_add,map_sum,map_mul,AlgHom.comp_apply,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply] using congrArg a (h r hr)

/-- The test uses the source equations and a proposed value. The
existence clause prevents an inconsistent system from certifying it. -/
def certifies (T : Set (Rule E (disk N))) (n : ℕ) (v u : E) (a : ℂ) : Prop :=
  (∃ L : E →ₗ[ℂ] Jet n, obeys T (short N n) L ∧ bottom n (L v) ≠ 0) ∧
  ∀ L : E →ₗ[ℂ] Jet n, obeys T (short N n) L → bottom n (L u) = a * bottom n (L v)

theorem certifies_sound {T : Set (Rule E (disk N))} {n v u a} (h : certifies T n v u a)
    {L : E →ₗ[ℂ] Series} (sol : obeys T (disk N).val L) (unit : constantCoeff (L v) ≠ 0) :
    a = constantCoeff (L u) / constantCoeff (L v) := by
  apply (eq_div_iff unit).mpr
  exact (h.2 _ (sol.map (truncateAt n))).symm

theorem certifies_complete {T : Set (Rule E (disk N))} {v u : E}
    {L : E →ₗ[ℂ] Series} (sol : obeys T (disk N).val L) (unit : constantCoeff (L v) ≠ 0)
    (d c : disk N) (nz : d ≠ 0)
    (ratio : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (f : disk N →ₐ[ℂ] B) (l : E →ₗ[ℂ] B), obeys T f l → f d * l u = f c * l v) :
    certifies T (initial d.val) v u (constantCoeff (L u) / constantCoeff (L v)) := by
  have ne : d.val ≠ 0 := fun e => nz (Subtype.ext e)
  have cross : d.val * L u = c.val * L v := ratio _ _ _ sol
  rw [← read_cross ne unit cross]
  refine ⟨⟨_,sol.map (truncateAt _),unit⟩,?_⟩
  intro l eq
  exact jet_read ne unit cross _ _ (ratio _ _ _ eq)

#print axioms certifies_sound
#print axioms certifies_complete
end MonsterRoute.Heat
