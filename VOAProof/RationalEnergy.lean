import SixthRelation
import VOA.Modularity.OmegaCentral
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.NormNum.Irrational

/-! Restrict the regular action to each energy eigenspace. Rationality
of energy traces in finite-dimensional representations makes every
eigenvalue rational. The weight-six polynomial then leaves only zero. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA Module LinearMap

private theorem no_rational_root (q : ℚ) :
    124 * (q : ℂ)^2 - 434 * (q : ℂ) + 374 ≠ 0 := by
  intro h
  have e : 124*q^2 - 434*q + 374 = 0 := by exact_mod_cast h
  have s : (124*q-217)^2 = 713 := by linear_combination 124 * e
  have t : ((124*q-217 : ℚ) : ℝ)^2 = 713 := by exact_mod_cast s
  have irr : Irrational (Real.sqrt 713) := by norm_num
  apply irr
  refine ⟨|124*q-217|,?_⟩
  rw [Rat.cast_abs,← Real.sqrt_sq_eq_abs,t]

variable {A : Type} [Ring A] [Algebra ℂ A] (w : A)
local notation "L" => Algebra.lmul ℂ A w

private def onEnergy (central : ∀ a, w*a = a*w) (h : ℂ) :
    A →ₐ[ℂ] Module.End ℂ (Module.End.eigenspace L h) where
  toFun a := (Algebra.lmul ℂ A a).restrict (by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change w*x = h • x at hx
    change w*(a*x) = h • (a*x)
    rw [← mul_assoc,central,mul_assoc,hx,mul_smul_comm])
  map_zero' := by ext x; exact zero_mul _
  map_one' := by ext x; exact one_mul _
  map_add' a b := by ext x; exact add_mul _ _ _
  map_mul' a b := by ext x; exact mul_assoc _ _ _
  commutes' c := by
    ext x
    change algebraMap ℂ A c * x.val = c • x.val
    rw [Algebra.smul_def]

private theorem onEnergy_self (central : ∀ a, w*a = a*w) (h : ℂ) :
    onEnergy w central h w = h • LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (Module.End.mem_eigenspace_iff.mp x.property)

variable {B : Type} [AddCommGroup B] [Module ℂ B] (V : VertexOperatorAlgebra B)
local notation "Z" => VOA.A V
local instance : Ring Z := instRingA V
local instance : Algebra ℂ Z := instAlgebraA V
local notation "E" => mk V V.conformalVector

def RationalEnergy : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (f : Z →ₐ[ℂ] Module.End ℂ M), ∃ q : ℚ, LinearMap.trace ℂ M (f E) = (q : ℂ)

theorem energy_zero [FiniteDimensional ℂ Z] (rat : RationalEnergy V)
    (rel : sixthVector V ∈ poleSpace V) :
    LinearMap.trace ℂ Z (Algebra.lmul ℂ Z E) = 0 := by
  let g := Algebra.lmul ℂ Z E
  have vanish (h : ℂ) (ev : g.HasEigenvalue h) : h = 0 := by
    let M := g.eigenspace h
    have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr ev
    let f : Z →ₐ[ℂ] Module.End ℂ M := onEnergy E (omega_central V) h
    have s : f E = h • LinearMap.id := onEnergy_self E _ h
    have pos : (Module.finrank ℂ M : ℂ) ≠ 0 := by exact_mod_cast
      (Module.finrank_pos (R := ℂ) (M := M)).ne'
    obtain ⟨q,hq⟩ := rat M f
    rw [s,map_smul,LinearMap.trace_id,smul_eq_mul] at hq
    have rational : ((q / (Module.finrank ℂ M : ℚ) : ℚ) : ℂ) = h := by
      push_cast
      exact (div_eq_iff pos).mpr hq.symm
    let F := (LinearMap.trace ℂ M).comp (f.toLinearMap.comp (mk V))
    have kill : ∀ x ∈ O V, F x = 0 := by
      intro x hx
      simp [F,(mk_eq_zero_iff V).mpr hx]
    have eigen (x) : F (zhuMul V V.conformalVector x) = h * F x := by
      have prod : mk V (zhuMul V V.conformalVector x) = E * mk V x :=
        (Amul_mk (zhuRingData_holds V) _ _).symm
      change LinearMap.trace ℂ M (f (mk V _)) = h * LinearMap.trace ℂ M (f (mk V x))
      rw [prod,map_mul,s,smul_mul_assoc,show (LinearMap.id : Module.End ℂ M) = 1 from rfl,
        one_mul,map_smul,smul_eq_mul]
    have z := (sixth_value V F h kill eigen).symm.trans (kill _ (poleSpace_le V rel))
    have nz : 124*h^2 - 434*h + 374 ≠ 0 := by rw [← rational]; exact no_rational_root _
    have y := (mul_eq_zero.mp z).resolve_left nz
    change LinearMap.trace ℂ M (f E) = 0 at y
    rw [s,map_smul,LinearMap.trace_id,smul_eq_mul] at y
    exact (mul_eq_zero.mp y).resolve_right pos
  change LinearMap.trace ℂ Z g = 0
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  exact Multiset.sum_eq_zero fun h hh => vanish h ((g.hasEigenvalue_iff_isRoot_charpoly h).mpr
    (Polynomial.isRoot_of_mem_roots hh))

#print axioms energy_zero
end MonsterRoute.Canonical.ZhuTest
