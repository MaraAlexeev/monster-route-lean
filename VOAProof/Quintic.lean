import ShellIsometry
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open MvPolynomial Module

/-! Interpolation on the lines of a rootless rank-24 shell. There are
exactly as many lines as degree-five monomials. All arithmetic is rational. -/
abbrev E := Fin 24
abbrev Poly := MvPolynomial E ℚ
abbrev H := homogeneousSubmodule E ℚ 5
abbrev Indices := (Finset.univ : Finset E).finsuppAntidiag 5

private def coefficients (σ : Type) [Fintype σ] [DecidableEq σ] (n : ℕ) :
    homogeneousSubmodule σ ℚ n →ₗ[ℚ] (↥((Finset.univ : Finset σ).finsuppAntidiag n) → ℚ) where
  toFun p i := p.val.coeff i.val
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := funext fun _ => coeff_smul _ _ _

private theorem index_mem {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ →₀ ℕ) (n : ℕ)
    (h : d.degree = n) : d ∈ Finset.univ.finsuppAntidiag n := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_,Finset.subset_univ _⟩
  rw [← h,Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ d.support)
    (fun i _ ne => Finsupp.notMem_support_iff.mp ne)).symm

private theorem coeff_inj (σ : Type) [Fintype σ] [DecidableEq σ] (n : ℕ) : Function.Injective (coefficients σ n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p zero
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  change p.val.coeff d = 0
  by_cases h : d.degree = n
  · exact congrFun zero ⟨d,index_mem d n h⟩
  exact IsHomogeneous.coeff_eq_zero p.property h

theorem quintic_bound : finrank ℚ H ≤ 98280 := by
  have t := LinearMap.finrank_le_finrank_of_injective (coeff_inj E 5)
  rw [Module.finrank_pi,Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ,Fintype.card_fin] at t
  exact t.trans (by decide)

abbrev Lat := VOA.IntegralLattice.{0}
variable {L : Lat}

structure System (L : Lat) where
  geo : Frame.Geometry L
  I : Type
  [finite : Fintype I]
  card : Fintype.card I = 98280
  v : I → L.carrier
  norm : ∀ i, L.form (v i) (v i) = 4
  inj : Function.Injective v
  apart : ∀ i j, v i ≠ -v j
  covers : ∀ x, L.form x x = 4 → ∃ i, x = v i ∨ x = -v i

attribute [instance] System.finite

def negVec (x : Minimal L) : Minimal L := ⟨-x.val,by simp [x.property]⟩

theorem system_exists (geo : Frame.Geometry L) : Nonempty (System L) := by
  classical
  have card := geo.2.2.2.2
  change Nat.card (Minimal L) = 196560 at card
  let := Nat.finite_of_card_ne_zero (by rw [card]; decide : Nat.card (Minimal L) ≠ 0)
  let := Fintype.ofFinite (Minimal L)
  rw [Nat.card_eq_fintype_card] at card
  let e := Fintype.equivFin (Minimal L)
  have inv (x : Minimal L) : negVec (negVec x) = x := Subtype.ext (neg_neg _)
  have diff (x : Minimal L) : e x ≠ e (negVec x) := by
    intro eq
    have t : x.val = -x.val := congrArg Subtype.val (e.injective eq)
    have z := congrArg (L.form x.val) t
    rw [map_neg,x.property] at z
    norm_num at z
  let s := Finset.univ.filter (fun x => e x < e (negVec x))
  let t := Finset.univ.filter (fun x => ¬ e x < e (negVec x))
  have flip (x) : e (negVec x) < e (negVec (negVec x)) ↔ ¬ e x < e (negVec x) := by
    rw [inv,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (diff x).symm⟩
  have equal : t.card = s.card := Finset.card_bij' (fun x _ => negVec x) (fun x _ => negVec x)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(flip x).mpr (Finset.mem_filter.mp hx).2⟩)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (flip x).mp h (Finset.mem_filter.mp hx).2⟩) (fun x _ => inv x) (fun x _ => inv x)
  have total : s.card + t.card = 196560 :=
    (Finset.card_filter_add_card_filter_not _).trans (Finset.card_univ.trans card)
  refine ⟨⟨geo,↥s,by rw [Fintype.card_coe]; omega,fun i => i.val.val,
    fun i => i.val.property,fun _ _ h => Subtype.ext (Subtype.ext h),?_,?_⟩⟩
  · intro i j h
    have z : i.val = negVec j.val := Subtype.ext h
    have a := (Finset.mem_filter.mp i.property).2
    rw [z,flip] at a
    exact a (Finset.mem_filter.mp j.property).2
  · intro x hx
    let u : Minimal L := ⟨x,hx⟩
    by_cases h : e u < e (negVec u)
    · exact ⟨⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,Or.inl rfl⟩
    · exact ⟨⟨negVec u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(flip u).mpr h⟩⟩,
        Or.inr (neg_neg x).symm⟩

variable (S : System L)
theorem System.bounds {i j : S.I} (ne : i ≠ j) :
    -2 ≤ L.form (S.v i) (S.v j) ∧ L.form (S.v i) (S.v j) ≤ 2 := by
  have a := S.geo.2.2.2.1 _ (sub_ne_zero.mpr (S.inj.ne ne))
  have b := S.geo.2.2.2.1 (S.v i + S.v j) (fun h => S.apart i j (eq_neg_of_add_eq_zero_left h))
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,S.norm,
    L.isSymm.eq (S.v j) (S.v i)] at a b
  omega

def B (x y : L.carrier) : ℚ := L.form x y
def Q (x : L.carrier) : ℚ := B (L := L) x x
def K (t q : ℚ) := 4*t^5 - 5*q*t^3 + q^2*t

def System.b := Module.finBasisOfFinrankEq ℤ L.carrier S.geo.1
def System.coords (x : L.carrier) (i : E) : ℚ := S.b.repr x i

theorem System.expand (f : L.carrier →ₗ[ℤ] ℤ) (x : L.carrier) :
    ∑ i, S.coords x i * (f (S.b i) : ℚ) = f x := by
  have t := congrArg f (S.b.sum_repr x)
  rw [map_sum] at t
  simp only [map_smul,smul_eq_mul] at t
  unfold System.coords
  exact_mod_cast t

def System.lin (f : L.carrier →ₗ[ℤ] ℤ) : Poly := ∑ i, X i * C (f (S.b i) : ℚ)
def System.quad : Poly := ∑ i, X i * S.lin (L.form (S.b i))
theorem System.lin_h (f) : (S.lin f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (isHomogeneous_C _ _)
theorem System.quad_h : S.quad.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (S.lin_h _)
theorem System.lin_eval (f x) : eval (S.coords x) (S.lin f) = (f x : ℚ) := by
  simp only [System.lin,map_sum,map_mul,eval_X,eval_C,S.expand]
theorem System.quad_eval (x) : eval (S.coords x) S.quad = Q (L := L) x := by
  simp only [System.quad,map_sum,map_mul,eval_X,S.lin_eval,L.isSymm.eq (S.b _) x]
  exact S.expand (L.form x) x

def System.kernel (i : S.I) : Poly :=
  let t := S.lin (L.form (S.v i))
  C 4 * t^5 + C (-5) * S.quad * t^3 + S.quad^2 * t

theorem System.kernel_h (i) : (S.kernel i).IsHomogeneous 5 := by
  have t := S.lin_h (L.form (S.v i))
  exact (((isHomogeneous_C E (4:ℚ)).mul (t.pow 5)).add
    (((isHomogeneous_C E (-5:ℚ)).mul S.quad_h).mul (t.pow 3))).add ((S.quad_h.pow 2).mul t)

theorem System.kernel_eval (i x) :
    eval (S.coords x) (S.kernel i) = K (B (L := L) (S.v i) x) (Q (L := L) x) := by
  simp only [System.kernel,map_add,map_mul,map_pow,eval_C,S.lin_eval,S.quad_eval,K,B]
  ring

theorem System.delta (i j : S.I) [DecidableEq S.I] :
    eval (S.coords (S.v j)) (S.kernel i) = if i = j then 2880 else 0 := by
  rw [S.kernel_eval,Q,B,B,S.norm]
  split
  · subst j; rw [S.norm]; norm_num [K]
  · rename_i ne
    obtain ⟨a,b⟩ := S.bounds ne
    generalize L.form (S.v i) (S.v j) = n at *
    interval_cases n <;> norm_num [K]

private def sample : H →ₗ[ℚ] (S.I → ℚ) where
  toFun p i := eval (S.coords (S.v i)) p.val
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp [smul_eq_C_mul]

private def combine (f : S.I → ℚ) : H :=
  ⟨∑ i, C (f i) * S.kernel i,IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_C _ _).mul (S.kernel_h i)⟩

private theorem sample_combine (f) (i) : sample S (combine S f) i = f i * 2880 := by
  classical
  change eval _ (∑ j, C (f j) * S.kernel j) = _
  simp only [map_sum,map_mul,eval_C,S.delta]
  simp

theorem sample_injective : Function.Injective (sample S) := by
  have := Module.Finite.of_injective (coefficients E 5) (coeff_inj E 5)
  have sur : Function.Surjective (sample S) := by
    intro f
    refine ⟨combine S (fun i => f i / 2880),funext fun i => ?_⟩
    rw [sample_combine,div_mul_cancel₀ _ (by norm_num : (2880:ℚ) ≠ 0)]
  have d := LinearMap.finrank_le_finrank_of_surjective sur
  have eq : finrank ℚ H = finrank ℚ (S.I → ℚ) := le_antisymm
    (by rw [Module.finrank_pi,S.card]; exact quintic_bound) d
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur

theorem System.interpolate_poly (p : Poly) (h : p.IsHomogeneous 5) :
    ∑ i, C (eval (S.coords (S.v i)) p) * S.kernel i = C 2880 * p := by
  let v : H := ⟨p,h⟩
  have eq : combine S (sample S v) = (2880:ℚ) • v := by
    apply sample_injective
    funext i
    rw [sample_combine,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  have t := congrArg Subtype.val eq
  rw [Submodule.coe_smul_of_tower,smul_eq_C_mul] at t
  exact t

/-- Exact interpolation for every homogeneous quintic. -/
theorem System.interpolate (p : Poly) (h : p.IsHomogeneous 5) (y : L.carrier) :
    ∑ i, eval (S.coords (S.v i)) p * K (B (L := L) (S.v i) y) (Q (L := L) y) =
      2880 * eval (S.coords y) p := by
  have t := congrArg (eval (S.coords y)) (S.interpolate_poly p h)
  simpa only [map_mul,map_sum,eval_C,S.kernel_eval] using t

#print axioms system_exists
#print axioms System.interpolate
end MonsterRoute.Canonical.Kissing
