import Currents
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.DirectSum.Module

/-! Generalized eigenspaces of a current zero mode grade all products.
Scaling this grading gives actual conformal automorphisms, even if the
operator has nontrivial Jordan blocks and infinitely many weights. -/
noncomputable section
namespace MonsterRoute.Spectrum
open VOA Module
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable (V : VertexOperatorAlgebra A) (a : V.grading 1)
abbrev D := V.zeroMode a 1
abbrev E := (D V a).maxGenEigenspace

theorem span : (⨆ c, E V a c) = ⊤ := by
  apply top_unique
  rw [← V.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun j x hx => ?_
  have := V.finrank j
  have m : (⟨x,hx⟩ : V.grading j) ∈ ⨆ c, (onGrade V a j).maxGenEigenspace c := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun y : V.grading j =>
    y.val ∈ ⨆ c, E V a c) m ?_ (Submodule.zero_mem _) ?_
  · intro c y hy
    apply Submodule.mem_iSup_of_mem c
    exact Module.End.mapsTo_genEigenspace_of_comp (f := onGrade V a j) (g := D V a)
      (V.grading j).subtype rfl c ⊤ hy
  · exact fun _ _ => Submodule.add_mem _

theorem on_parts (P : A → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (single : ∀ c x, x ∈ E V a c → P x) (x : A) : P x :=
  Submodule.iSup_induction (E V a) (motive := P)
    (show x ∈ ⨆ c, E V a c by rw [span]; trivial) single zero add

theorem product (c d : ℂ) (n : ℤ) (x y : A) (hx : x ∈ E V a c) (hy : y ∈ E V a d) :
    V.smul x n y ∈ E V a (c+d) := by
  let op (b : ℂ) := D V a - b • (1 : End ℂ A)
  have rule (u v) : op (c+d) (V.smul u n v) =
      V.smul (op c u) n v + V.smul u n (op d v) := by
    change D V a _ - (c+d) • V.smul u n v =
      V.smul (D V a u - c • u) n v + V.smul u n (D V a v - d • v)
    rw [sub_eq_add_neg (D V a u),sub_eq_add_neg (D V a v),
      ← neg_one_smul ℂ (c • u),← neg_one_smul ℂ (d • v),
      PreVertexAlgebra.smul_add_left,PreVertexAlgebra.smul_add_right,
      PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_left,
      PreVertexAlgebra.smul_smul_right,PreVertexAlgebra.smul_smul_right,
      add_smul,neg_one_smul,neg_one_smul]
    have h : D V a (V.smul u n v) - V.smul u n (D V a v) = V.smul (D V a u) n v :=
      V.zeroMode_isDerivation a u v n
    rw [← h]; abel
  obtain ⟨r,hr⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨s,hs⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  suffices ∀ k r s : ℕ, r+s ≤ k → ∀ u v, (op c ^ r) u = 0 → (op d ^ s) v = 0 →
      V.smul u n v ∈ E V a (c+d) from this (r+s) r s le_rfl x y hr hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r s le u v hu hv
    cases r with
    | zero => simp at hu; subst u; simp
    | succ r =>
      cases s with
      | zero => simp at hv; subst v; simp
      | succ s =>
        rw [pow_succ,Module.End.mul_apply] at hu hv
        have p := ih (r+s+1) (by omega) r (s+1) (by omega) (op c u) v hu
          (by rw [pow_succ,Module.End.mul_apply]; exact hv)
        have q := ih (r+s+1) (by omega) (r+1) s (by omega) u (op d v)
          (by rw [pow_succ,Module.End.mul_apply]; exact hu) hv
        have m := (E V a (c+d)).add_mem p q
        rw [← rule] at m
        obtain ⟨b,hb⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp m
        exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
          ⟨b+1,by rw [pow_succ,Module.End.mul_apply]; exact hb⟩

theorem internal : DirectSum.IsInternal (E V a) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (D V a).independent_maxGenEigenspace (span V a)

open scoped DirectSum
open Classical in
def scale (t : ℂ) : End ℂ A :=
  (DirectSum.toModule ℂ ℂ A (fun c => Complex.exp (t*c) • (E V a c).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (E V a)) (internal V a)).symm.toLinearMap

theorem scale_part (t c : ℂ) (x : A) (hx : x ∈ E V a c) :
    scale V a t x = Complex.exp (t*c) • x := by
  classical
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap (E V a)) (internal V a)
  let y := DirectSum.lof ℂ ℂ (fun j => ↥(E V a j)) c ⟨x,hx⟩
  have eq : b y = x := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ℂ A (fun j => Complex.exp (t*j) • (E V a j).subtype) (b.symm x) = _
  rw [← eq,b.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof,LinearMap.smul_apply]; rfl

theorem cancel (t : ℂ) (x : A) : scale V a (-t) (scale V a t x) = x := by
  refine on_parts V a (fun y => scale V a (-t) (scale V a t y) = y) (by simp)
    (fun _ _ h k => by rw [map_add,map_add,h,k]) ?_ x
  intro c y hy
  rw [scale_part V a t c y hy,map_smul,scale_part V a (-t) c y hy,smul_smul,
    ← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_smul]

theorem fixes (t : ℂ) (x : A) (hx : D V a x = 0) : scale V a t x = x := by
  have m : x ∈ E V a 0 :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1,by simp [hx]⟩
  rw [scale_part V a t 0 x m,mul_zero,Complex.exp_zero,one_smul]

def symmetry (t : ℂ) : Aut V where
  toLinearEquiv :=
    { scale V a t with
      invFun := scale V a (-t)
      left_inv := cancel V a t
      right_inv := fun x => by have h := cancel V a (-t) x; rw [neg_neg] at h; exact h }
  map_vacuum := fixes V a t _ (V.zeroMode_one_vacuum a)
  map_omega := fixes V a t _ (by
    unfold D
    rw [← Screening.screening_eq_zeroMode]
    exact Screening.screening_conformalVector V a.property)
  map_smul' := by
    intro x n y
    let P (u v) := scale V a t (V.smul u n v) = V.smul (scale V a t u) n (scale V a t v)
    change P x y
    refine on_parts V a (fun u => P u y) (by simp [P])
      (fun _ _ h k => by unfold P at *; rw [PreVertexAlgebra.smul_add_left,map_add,map_add,
        PreVertexAlgebra.smul_add_left,h,k]) ?_ x
    intro c u hu
    refine on_parts V a (P u) (by simp [P])
      (fun _ _ h k => by unfold P at *; rw [PreVertexAlgebra.smul_add_right,map_add,map_add,
        PreVertexAlgebra.smul_add_right,h,k]) ?_ y
    intro d v hv
    unfold P
    rw [scale_part V a t _ _ (product V a c d n u v hu hv),scale_part V a t c u hu,
      scale_part V a t d v hv,PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_right,
      smul_smul,mul_add,Complex.exp_add]

theorem infinite_of_weight (c : ℂ) (hc : c ≠ 0) (x : A) (hx : x ∈ E V a c)
    (ne : x ≠ 0) : Infinite (Aut V) := by
  apply Infinite.of_injective (fun r : ℝ => symmetry V a ((r:ℂ)/c))
  intro r s e
  have t : scale V a ((r:ℂ)/c) x = scale V a ((s:ℂ)/c) x :=
    congrArg (fun z : Aut V => z x) e
  rw [scale_part V a _ c x hx,scale_part V a _ c x hx,div_mul_cancel₀ _ hc,div_mul_cancel₀ _ hc,
    ← Complex.ofReal_exp,← Complex.ofReal_exp] at t
  exact Real.exp_injective (Complex.ofReal_injective (smul_left_injective ℂ ne t))

theorem nil (fin : Finite (Aut V)) : IsLocNilp (D V a) := by
  intro x
  have m : x ∈ E V a 0 := by
    refine on_parts V a (fun y => y ∈ E V a 0) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) ?_ x
    intro c y hy
    by_cases h : c = 0
    · exact h ▸ hy
    by_cases z : y = 0
    · exact z.symm ▸ Submodule.zero_mem _
    have := infinite_of_weight V a c h y hy z
    exact (not_finite (Aut V)).elim
  simpa only [zero_smul,sub_zero] using (Module.End.mem_maxGenEigenspace _ _ _).mp m

theorem zero (fin : Finite (Aut V)) (x : A) : V.smul a 0 x = 0 := by
  have nilp := nil V a fin
  have vanish (y) (h : D V a (D V a y) = 0) : D V a y = 0 := by
    by_contra ne
    have := inner_line V a nilp y ne h
    exact not_finite (Aut V)
  have descend (n : ℕ) : (D V a ^ (n+1)) x = 0 → D V a x = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply] at h
      apply ih
      rw [pow_succ',Module.End.mul_apply]
      exact vanish _ h
  obtain ⟨k,hk⟩ := nilp x
  exact descend k (by rw [pow_succ',Module.End.mul_apply,hk,map_zero])

#print axioms zero
#print axioms symmetry
end MonsterRoute.Spectrum
