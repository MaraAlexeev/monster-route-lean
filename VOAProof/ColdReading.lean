import ColdRatio
import EnergyReading

/-! The normalized values of any numerical solutions approach the
normalized ground readings. No convergence of the twist is assumed. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional Offset
set_option maxHeartbeats 1200000

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def numerical (g : Aut V) (N : ℕ) (x : ℝ) (F : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (D p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
    ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
    ∀ r : Fin N, ((r.val:ℤ)+j)%N = 0 →
      F (circle V u v (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2)) +
        ∑ m ∈ range (width D), thermal (shift r) m x * F (sqMode V m u v) = 0

variable {V} {g : Aut V} {N : ℕ}

theorem numerical_window {x : ℝ} (hx : 0 < x) {F : A →ₗ[ℂ] ℂ} (sol : numerical V g N x F)
    {D : ℕ} (P : A →ₗ[ℂ] gradeLE V D) (inv : retracts V P) :
    obeys (equations V P g N) (evaluate N hx) (F.comp (gradeLE V D).subtype) := by
  rintro _ ⟨p,q,u,v,j,r,hp,hq,le,hu,hv,phase,hr,rfl⟩
  have a := gradeLE_mono V le (circle_filtered V hu hv
    ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2))
  have b (m : ℕ) : sqMode V m u v ∈ gradeLE V D :=
    gradeLE_mono V (by omega) (sq_filtered V hu hv m (by omega))
  simp only [LinearMap.comp_apply,returns V P inv a,returns V P inv (b _),evaluate_coefficient]
  exact sol D p q hp hq le u hu v hv j phase r hr

theorem nome_ne (N : ℕ) (x : ℝ) : nome N x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

variable {ι : Type} {l : Filter ι} {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (cold : Tendsto x l atTop) (F : ι → A →ₗ[ℂ] ℂ) (sol : ∀ i, numerical V g N (x i) (F i))
    (nz : ∀ i, F i V.vacuum ≠ 0) (s : Sample g N)
    (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V)

include hx cold sol nz pos per sr hol

theorem cold_reading {j : ℕ} {u : A} (hu : u ∈ V.grading j) :
    Tendsto (fun i => F i u / F i V.vacuum) l
      (𝓝 (constantCoeff (Z s u) / constantCoeff (Z s V.vacuum))) := by
  have van := (Canonical.ZhuTest.dimension_iff sr.toStronglyFinite.vacuum_ne_zero).mp
    (holomorphic_dimension V sr hol)
  obtain ⟨D,big,cover⟩ := full_window V sr.c2Cofinite van j
  obtain ⟨P,hp⟩ := (gradeLE V D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (gradeLE V D).subtype_injective)
  have inv : retracts V P := fun y => LinearMap.congr_fun hp y
  obtain ⟨T,inc,_,d,c,dn,ratio⟩ := window_ratio V P g N inv cover pos per (P u)
  have v : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have w : u ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) hu
  have n : Tendsto (fun i => nome N (x i)) l (𝓝 0) := by
    have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (cold.atTop_div_const (show (0:ℝ) < N by exact_mod_cast pos))
    simpa [Function.comp_def,nome,neg_div] using (Complex.continuous_ofReal.continuousAt.tendsto.comp t)
  have h := obeys_window V P g N inv _ (solution s per)
  have eq := ratio _ _ _ (fun r hr => h r (inc hr))
  simp only [LinearMap.comp_apply,returns V P inv v,returns V P inv w] at eq
  refine ratio_limit n (fun i => nome_ne _ _) (nome_ne N 1)
    (fun e => dn (Subtype.ext e)) (vacuum_unit s) eq (at_reads one_pos d) (at_reads one_pos c)
    (fun i => at_reads (hx i) d) (fun i => at_reads (hx i) c) nz ?_
  intro i
  have b := numerical_window (hx i) (sol i) P inv
  have t := ratio _ _ _ (fun r hr => b r (inc hr))
  simp only [LinearMap.comp_apply,returns V P inv v,returns V P inv w] at t
  exact t

theorem cold_energy : Tendsto (fun i => F i V.conformalVector / F i V.vacuum) l (𝓝 s.w) := by
  rw [← lowest_reading s]
  exact cold_reading hx cold F sol nz s pos per sr hol (j := 2) V.conformal_mem

#print axioms cold_reading
#print axioms cold_energy
#check cold_energy
end MonsterRoute.Heat
