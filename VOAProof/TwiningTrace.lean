import TwiningRows
import InsertedWard
import CharacterTest
import VOA.Moonshine.MoonshineCNTrace

/-! The trace with an actual automorphism inserted satisfies the
finite equations. The ratio for the conformal vector then survives
specialization wherever its denominator is nonzero. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

variable (sr : StronglyRational V) (g : Aut V)
abbrev twine := series (ordinary sr) (insertAut sr g)

theorem formal_rows (pos : 0 < N) (P : A →ₗ[ℂ] gradeLE V D) (inv : retracts V P) :
    obeys (rows P g pos) (disk 1).val ((twine sr g).comp (gradeLE V D).subtype) := by
  rintro _ ⟨p,q,u,v,j,hp,hq,le,hu,hv,phase,rfl⟩
  have a := gradeLE_mono V le (circle_filtered V hu hv (p:ℂ) (D+2))
  rw [integral_circle _ _ (by omega)] at a
  have b (m : ℕ) : sqMode V m u v ∈ gradeLE V D :=
    gradeLE_mono V (by omega) (sq_filtered V hu hv m (by omega))
  simp only [LinearMap.comp_apply,returns V P inv a,returns V P inv (b _)]
  simp only [sqMode_of_mem_grading V hu,Int.toNat_natCast]
  have h : u ∈ (1 : Aut V).twistedEigenspace 1 0 := by
    rw [← phase_eq,mem,pow_zero,one_smul]; rfl
  rw [← phase_eq,mem] at phase
  have nz : Fractional.root N ^ j ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_unit pos]; exact one_ne_zero)
  have t := ward (ordinary sr) (insertAut sr g) nz (one_pow 1) hp hu hv h (0 : Fin 1)
    (by decide) (aut_phase sr phase) (width D) (cut_at V hu hv (by unfold width; omega))
    (D+2) (fun i hi => cut_at V hu hv (K := D) (by omega) _ (by omega))
  simp only [Nat.cast_one,Fin.val_zero,Nat.cast_zero,mul_one,add_zero,Int.cast_natCast,
    div_one,integral_circle u v (show p+1 ≤ D+2 by omega)] at t
  exact t

theorem formal_energy (hol : Holomorphic V) (pos : 0 < N) (per : g^N = 1) :
    ∃ (D : ℕ) (P : A →ₗ[ℂ] gradeLE V D), 2 ≤ D ∧ retracts V P ∧
    ∃ T ⊆ rows P g pos, T.Finite ∧ ∃ d c : disk 1, d ≠ 0 ∧
      d.val * twine sr g V.conformalVector = c.val * twine sr g V.vacuum ∧
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : disk 1 →ₐ[ℂ] B)
        (L : gradeLE V D →ₗ[ℂ] B), obeys T f L →
        f d * L (P V.conformalVector) = f c * L (P V.vacuum) := by
  have van := (Canonical.ZhuTest.dimension_iff sr.toStronglyFinite.vacuum_ne_zero).mp
    (holomorphic_dimension V sr hol)
  obtain ⟨D,big,cover⟩ := full_window V sr.c2Cofinite van 2
  obtain ⟨P,hp⟩ := (gradeLE V D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (gradeLE V D).subtype_injective)
  have inv : retracts V P := fun x => LinearMap.congr_fun hp x
  obtain ⟨T,inc,fin,d,c,nz,r⟩ := ratio P g pos per inv cover (P V.conformalVector)
  refine ⟨D,P,big,inv,T,inc,fin,d,c,nz,?_,r⟩
  have h := formal_rows sr g pos P inv
  have t := r _ _ _ (fun i hi => h i (inc hi))
  have v : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have u : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
  simp only [LinearMap.comp_apply,returns V P inv v,returns V P inv u] at t
  exact t

#print axioms formal_energy
end MonsterRoute.Heat.Twining
end

/-! Identify the two formal series in the energy equation with
the McKay–Thompson series and its logarithmic variable derivative.
Our power series includes the leading factor q. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.ConwayNorton

theorem equal_trace {S T : Submodule ℂ A} (e : S = T)
    (f : End ℂ S) (h : End ℂ T) (same : ∀ (x : S) (y : T), x.val = y.val → (f x).val = (h y).val) :
    LinearMap.trace ℂ S f = LinearMap.trace ℂ T h := by
  subst T
  rw [show f = h from LinearMap.ext (fun x => Subtype.ext (same x x rfl))]

variable (sr : StronglyRational V) (g : Aut V)

theorem vacuum_trace (m : ℕ) :
    coeff m (twine sr g V.vacuum) = gradedAutTrace V g m := by
  let s := ordinary sr
  let H := insertAut sr g
  rw [twine,coeff_series,keep_eq _ V.vacuum_mem,show ((0:ℤ)-1)*(1:ℕ) = -((1:ℕ):ℤ) by norm_num]
  change LinearMap.trace ℂ (piece s m) (block s m m (H.op.comp (s.twist.YM V.vacuum (-((1:ℕ):ℤ))))) =
    LinearMap.trace ℂ _ (gradedAutAction V m g)
  apply equal_trace (ordinary_piece sr m)
  intro x y eq
  have t : s.twist.YM V.vacuum (-((1:ℕ):ℤ)) x.val = x.val := by
    rw [s.twist.vacuum_YM,ite_eq_left rfl]; rfl
  change (internalProjTo s.twist.isInternal _ (H.op (s.twist.YM V.vacuum (-((1:ℕ):ℤ)) x.val))).val = g y.val
  let z : piece s m := ⟨H.op x.val,H.graded _ _ x.property⟩
  rw [t,internalProjTo_coe s.twist.isInternal _ z]
  exact congrArg g eq

theorem weighted_trace (m : ℕ) :
    coeff m (twine sr g V.conformalVector) = (m:ℂ) * gradedAutTrace V g m := by
  rw [← vacuum_trace sr,twine,coeff_series,coeff_series,keep_eq _ V.vacuum_mem,
    keep_eq _ V.conformal_mem,show ((0:ℤ)-1)*(1:ℕ) = -((1:ℕ):ℤ) by norm_num,
    show ((2:ℤ)-1)*(1:ℕ) = (1:ℕ) by norm_num,← smul_eq_mul,← map_smul]
  apply agree
  intro x hx
  rw [LinearMap.smul_apply,(ordinary sr).twist.vacuum_YM,(ordinary sr).twist.L0_weight _ _ hx]
  simp [level,ordinary]; rfl

include sr in
theorem vacuum_one : gradedAutTrace V g 0 = 1 := by
  have t : gradedAutAction V 0 g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le x.property)
    apply Subtype.ext
    change g.toLinearEquiv x.val = x.val
    rw [← h,map_smul,g.map_vacuum]
  let := V.finrank 0
  rw [gradedAutTrace,t,LinearMap.trace_id,sr.toStronglyFinite.finrank_grading_zero_eq_one,Nat.cast_one]

theorem moon_trace (sr : StronglyRational VnatVOA) (a : Aut VnatVOA) :
    twine sr a VnatVOA.vacuum = mckayThompsonShift a := by
  apply PowerSeries.ext
  intro m
  rw [vacuum_trace,mckayThompsonShift,map_add]
  cases m with
  | zero => simp [vacuum_one sr]
  | succ m => simp [mckayThompson_coeff]

#print axioms weighted_trace
#print axioms moon_trace
end MonsterRoute.Heat.Twining
end
