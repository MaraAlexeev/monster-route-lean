import LevelRecurrence
import CharacterLevels

/-! Read any coefficient of the character divided by the dimension
of its lowest space. In the test w and u stand for representatives
of two jets. Only their coefficients through n are used. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional MonsterRoute.Products
set_option maxHeartbeats 1150000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ}

open PowerSeries

def level_test (g : Aut V) (N m : ℕ) (a : ℂ) : Prop :=
  ∃ h, energy_test g N h ∧
  ∃ (D : ℕ) (P : A →ₗ[ℂ] gradeLE V D), 2 ≤ D ∧ retracts V P ∧
  ∃ T ⊆ equations V P g N, T.Finite ∧ ∃ n, m ≤ n ∧
    ∀ L : gradeLE V D →ₗ[ℂ] Jet n, obeys T (short N n) L →
      ∀ w u : Series, L (P V.vacuum) = truncateAt n w →
        L (P V.conformalVector) = truncateAt n u → spectrumThrough N h m w u →
          coeff m w = a * coeff 0 w

variable (s : Sample g N)
def relative_size (m : ℕ) : ℂ := (finrank ℂ (piece s m) : ℂ) / s.size

theorem level_iff (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V)
    (m : ℕ) (a : ℂ) : level_test g N m a ↔ a = relative_size s m := by
  have spec : spectrumThrough N s.w m (Z s V.vacuum) (Z s V.conformalVector) :=
    fun i _ => conformal_level s i
  constructor
  · rintro ⟨h,test,D,P,big,inv,T,inc,_,n,_,read⟩
    have eq := correct s per test
    subst h
    have v : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
    have u : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
    have t := obeys_window V P g N inv _ (solution s per)
    have sub : obeys T (disk N).val ((Z s).comp (gradeLE V D).subtype) := fun r hr => t r (inc hr)
    have e := read _ (sub.map (truncateAt n)) _ _
      (by simp only [LinearMap.comp_apply,returns V P inv v,AlgHom.toLinearMap_apply])
      (by simp only [LinearMap.comp_apply,returns V P inv u,AlgHom.toLinearMap_apply]) spec
    rw [vacuum_level s m,vacuum_coeff] at e
    exact (eq_div_iff s.size_ne).mpr e.symm
  rintro rfl
  have van := (Canonical.ZhuTest.dimension_iff sr.toStronglyFinite.vacuum_ne_zero).mp
    (holomorphic_dimension V sr hol)
  obtain ⟨D,big,cover⟩ := full_window V sr.c2Cofinite van 2
  obtain ⟨P,hp⟩ := (gradeLE V D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (gradeLE V D).subtype_injective)
  have inv : retracts V P := fun x => LinearMap.congr_fun hp x
  obtain ⟨T,inc,fin,d,c,nz,ratio⟩ := window_ratio V P g N inv cover pos per (P V.conformalVector)
  refine ⟨s.w,complete s pos per sr hol,D,P,big,inv,T,inc,fin,initial d.val+m,by omega,?_⟩
  intro L sol w u hw hu approx
  have v : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have b : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
  have t := obeys_window V P g N inv _ (solution s per)
  have eq := ratio _ _ _ (fun r hr => t r (inc hr))
  simp only [LinearMap.comp_apply,returns V P inv v,returns V P inv b] at eq
  have jet := ratio _ _ _ sol
  rw [hw,hu] at jet
  have read := recover_level pos (d := d.val) (c := c.val)
    (fun e => nz (Subtype.ext e)) (vacuum_unit s) eq spec approx (by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_mul,map_mul]
      exact sub_eq_zero.mpr jet)
  rw [read,vacuum_level s m,vacuum_coeff,relative_size]
  ring

#print axioms level_iff
#check level_iff
end MonsterRoute.Heat
