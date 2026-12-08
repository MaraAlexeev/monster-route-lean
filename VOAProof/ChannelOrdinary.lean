import OrdinaryEquation
import FuchsianSlit
import ChannelResidue

/-! For ordinary intertwining channels, agreement on two real
intervals suffices. Convergence, continuation and the fractional
residue follow from the regular equations and lower truncation. -/
noncomputable section
namespace MonsterRoute.Channels
open Complex VOA VOA.Huang.Convergence VOA.Huang.FrobeniusLog
open VOA.VertexOperatorAlgebra Module

private theorem shifted_sum {a : ℂ} {s : ℤ → ℂ} {b : ℤ} {G : PowerSeries ℂ}
    (ha : ‖a‖ ≤ 1) (lo : ∀ n, n < b → s n = 0) (h : RatFuchsian a 0 G)
    (co : ∀ i : ℕ, PowerSeries.coeff i G = s (b+i))
    {z : ℂ} (nz : z ≠ 0) (r : ‖z‖ < 1) :
    HasSum (fun n => s n * z^n) (z^b * psEval G z) := by
  let f (i : ℕ) : ℤ := b+i
  have inj : Function.Injective f := by intro i j e;unfold f at e;omega
  have supp (n : ℤ) (ne : n ∉ Set.range f) : s n * z^n = 0 := by
    have l : n < b := by
      by_contra u
      exact ne ⟨(n-b).toNat,by unfold f;omega⟩
    rw [lo n l,zero_mul]
  apply (inj.hasSum_iff supp).mp
  refine ((summable_of_ratFuchsian ha h r).of_norm.hasSum.mul_left (z^b)).congr_fun fun i => ?_
  change s (b+i) * z^(b+i:ℤ) = z^b * (PowerSeries.coeff i G * z^i)
  rw [co,zpow_add₀ nz,zpow_natCast]
  ring

theorem Regular.converges {a : ℂ} {s : ℤ → ℂ} (h : Regular a s) (ha : ‖a‖ ≤ 1) :
    Converges s := by
  obtain ⟨_,l,_,q,c⟩ := h
  exact fun _ n r => (shifted_sum ha l q c n r).summable

private theorem inv_ray {z : ℂ} (h : z ∈ slit) : ¬((z⁻¹).im = 0 ∧ 1 ≤ (z⁻¹).re) := by
  rintro ⟨e,p⟩
  have t : ((z⁻¹).re:ℂ) = z⁻¹ := Complex.ext rfl (by simp [e])
  have k : (((((z⁻¹).re)⁻¹):ℝ):ℂ) = z := by rw [ofReal_inv,t,inv_inv]
  apply h
  generalize (z⁻¹).re = a at p k
  rw [← k,ofReal_re,ofReal_im]
  exact ⟨rfl,inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ p⟩

theorem Regular.exterior {s : ℤ → ℂ} (h : Regular 1 (fun n => s (-n))) :
    ∃ F : ℂ → ℂ, (∀ z ∈ slit, DifferentiableAt ℂ F z) ∧
      ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n => s n * z^n) (F z) := by
  obtain ⟨b,l,G,q,c⟩ := h
  obtain ⟨f,d,e⟩ := continue_ray q
  refine ⟨fun z => z⁻¹ ^ b * f z⁻¹,?_,?_⟩
  · intro z hz
    have n : z ≠ 0 := by rintro rfl;norm_num [slit] at hz
    have i : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z := differentiableAt_id.inv n
    exact (i.zpow (Or.inl (inv_ne_zero n))).mul ((d _ (inv_ray hz)).comp z i)
  · intro z p
    have n : z ≠ 0 := by rintro rfl;simp at p;linarith
    have a : ‖z⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ p
    dsimp only
    rw [e _ a]
    apply (Equiv.neg ℤ).hasSum_iff.mp
    exact (shifted_sum (by simp) l q c (inv_ne_zero n) a).congr_fun (fun i => by
      simp [zpow_neg])

def RealAgreement (p : ℂ) (s t d : ℤ → ℂ) : Prop :=
  (∀ x : ℝ, 1 < x → x < 3/2 → value s x = (x:ℂ)^p * value d ((x:ℂ)-1)) ∧
  (∀ x : ℝ, 1/2 < x → x < 1 → value t x = (x:ℂ)^p * value d ((x:ℂ)-1))

theorem matches_of_regular {p : ℂ} {s t d : ℤ → ℂ} (a : Regular 1 (fun n => s (-n)))
    (b : Regular 1 t) (c : Regular (-1) d) (e : RealAgreement p s t d) : Matches p s t d := by
  obtain ⟨F,r,h⟩ := a.exterior
  refine ⟨b.converges (by simp),c.converges (by simp),F,r,h,?_,e.2⟩
  intro x l u
  have t : 1 < ‖(x:ℂ)‖ := by rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];exact l
  exact (h x t).tsum_eq.symm.trans (e.1 x l u)

#print axioms matches_of_regular
end MonsterRoute.Channels
