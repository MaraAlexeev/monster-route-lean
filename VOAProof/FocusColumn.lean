import ExactReturns
import ColumnFixedJacobi

/-! The ordinary output can be split by weight. Each such observation
kills all sufficiently negative outer modes, uniformly in the input.
Together, after just one extra insertion, they separate the column. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)


abbrev origin := (T.rows T.baseIndex).X.twist

open Classical in
def focus (j : Fin n) (t : ℂ) : T.space j →ₗ[ℂ] T.origin.weight t :=
  letI := DirectSum.IsInternal.chooseDecomposition T.origin.weight T.origin.isInternal
  (DirectSum.component ℂ ℂ (fun h => T.origin.weight h) t).comp
    ((DirectSum.decomposeLinearEquiv T.origin.weight).toLinearMap.comp (T.read j T.baseIndex))

theorem focus_eq {x y : T.space j} (eq : T.terminal j x = T.terminal j y) (t : ℂ) :
    T.focus j t x = T.focus j t y := by
  have e : T.read j T.baseIndex x = T.read j T.baseIndex y :=
    congrArg Subtype.val (T.output_injective j eq)
  unfold focus
  simp only [LinearMap.comp_apply,e]

theorem by_focus {x y : T.space j} (eq : ∀ t, T.focus j t x = T.focus j t y) :
    T.terminal j x = T.terminal j y := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition T.origin.weight T.origin.isInternal
  apply congrArg (T.output j)
  apply Subtype.ext
  change T.read j T.baseIndex x = T.read j T.baseIndex y
  apply (DirectSum.decomposeLinearEquiv T.origin.weight).injective
  exact DFinsupp.ext (fun t => eq t)

theorem focus_off {h t : ℂ} {x : T.space j} (hx : x ∈ T.grade j h) (ne : h ≠ t) :
    T.focus j t x = 0 := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition T.origin.weight T.origin.isInternal
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne T.origin.weight (hx T.baseIndex) ne

namespace Column
variable {T} (C : T.Column j)

theorem focus_below (t : ℂ) (v : B) :
    ∃ d : ℤ, ∀ k < d, ∀ x, T.focus j t (C.field v k x) = 0 := by
  refine DoubleCover.by_grade W
    (fun u => ∃ d : ℤ, ∀ k < d, ∀ x, T.focus j t (C.field u k x) = 0) ?_ ?_ v
  · intro m u hu
    refine ⟨⌊(n:ℝ)*(m-1-t.re)⌋,fun k hk => ?_⟩
    suffices (T.focus j t).comp (C.field u k) = 0 from LinearMap.congr_fun this
    rw [← sub_eq_zero,sub_zero,← LinearMap.ker_eq_top]
    apply top_unique
    rw [← T.spans j]
    refine iSup_le fun h x hx => ?_
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    by_cases z : x = 0
    · simp [z]
    apply T.focus_off (C.shift hu hx k)
    intro eq
    have nh := T.nonnegative j h (fun e => z (by rw [e,Submodule.mem_bot] at hx; exact hx))
    have nn : (0:ℝ) < n := by exact_mod_cast T.pos
    have small := lt_of_lt_of_le (Int.cast_lt.mpr hk) (Int.floor_le ((n:ℝ)*(m-1-t.re)))
    have b := (div_lt_iff₀ nn).mpr (by rwa [mul_comm] : (k:ℝ) < ((m:ℝ)-1-t.re)*n)
    have r := congrArg Complex.re eq
    rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_div] at r
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.one_re] at r
    linarith
  · rintro u w ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨min a b,fun k hk x => by
      simp [ha k (lt_min_iff.mp hk).1,hb k (lt_min_iff.mp hk).2]⟩

theorem separate (sv : V.IsSimple) {x y : T.space j}
    (h : ∀ t u k, T.focus j t (C.field u k x) = T.focus j t (C.field u k y)) :
    x = y := by
  funext i
  apply Function.LeftInverse.injective (C.probe i).left
  funext k
  rw [← C.read_probe (C.exact_returns sv),← C.read_probe (C.exact_returns sv)]
  exact T.by_focus (fun t => h t _ _)

#print axioms focus_below
#print axioms separate
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
