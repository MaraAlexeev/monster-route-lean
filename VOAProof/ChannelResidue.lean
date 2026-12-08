import SlitDiscs
import FractionalLaurent
import VOA.Classification.COne.McRaeO5bLaurent

/-! Analytic association at positive real arguments implies the
fractional residue identity. The exterior channel is continued off
[0,1] after removal of its common fractional power. -/
noncomputable section
open Set Filter Topology Complex VOA VOA.Huang.HKLLoc VOA.Classification.COne.McRaeO5b
namespace MonsterRoute.Channels

def value (s : ℤ → ℂ) (z : ℂ) := ∑' n : ℤ, s n * z^n
def Converges (s : ℤ → ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → Summable (fun n : ℤ => s n * z^n)

private theorem analytic {s : ℤ → ℂ} {k : ℤ} (l : ∀ m, m < k → s m = 0)
    (c : Converges s) {z : ℂ} (nz : z ≠ 0) (h : ‖z‖ < 1) :
    DifferentiableAt ℂ (value s) z := by
  let L := (-k).toNat
  let g (w : ℂ) := ∑ j ∈ Finset.range L, s (-((j:ℤ)+1)) * w^(-((j:ℤ)+1))
  have a (w : ℂ) (n : w ≠ 0) (t : ‖w‖ < 1) :
      HasSum (fun j : ℕ => s j * w^j) (value s w - g w) :=
    hasSum_nat_of_int L (fun i hi => l _ (by unfold L at hi;omega)) (c w n t).hasSum
  have b (w : ℂ) (t : ‖w‖ < 1) : Summable (fun j : ℕ => s j * w^j) := by
    by_cases n : w = 0
    · subst w
      refine summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset ?_)
      intro i p
      by_contra f
      exact p (by simp [show i ≠ 0 from f])
    exact (a w n t).summable
  have d : DifferentiableAt ℂ g z := by
    unfold g
    fun_prop (disch:=simp [nz])
  apply ((differentiableAt_powerSeries (fun j => s j) b h).add d).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds nz,isOpen_lt continuous_norm continuous_const |>.mem_nhds h]
    with w n t
  simp only [Pi.add_apply,(a w n t).tsum_eq,sub_add_cancel]

def Matches (p : ℂ) (s t d : ℤ → ℂ) : Prop :=
  Converges t ∧ Converges d ∧ ∃ F : ℂ → ℂ,
    (∀ z ∈ slit, DifferentiableAt ℂ F z) ∧
    (∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n => s n * z^n) (F z)) ∧
    (∀ x : ℝ, 1 < x → x < 3/2 → F x = (x:ℂ)^p * value d ((x:ℂ)-1)) ∧
    (∀ x : ℝ, 1/2 < x → x < 1 → value t x = (x:ℂ)^p * value d ((x:ℂ)-1))

private theorem outside {z : ℂ} (h : 1 < ‖z‖) : z ∈ slit := by
  rintro ⟨a,b,c⟩
  have r : (z.re:ℂ) = z := Complex.ext rfl (by simp [a])
  rw [← r,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b] at h
  exact (not_lt_of_ge c h)

private theorem in_disc {x : ℝ} (l : 0 < x) (r : x < 2) (n : x ≠ 1) :
    (x:ℂ)-1 ≠ 0 ∧ ‖(x:ℂ)-1‖ < 1 := by
  refine ⟨sub_ne_zero.mpr (by simpa using n),?_⟩
  rw [← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith

theorem extend_reversed {p : ℂ} {t d : ℤ → ℂ} {i j : ℤ}
    (l : ∀ n, n < i → t n = 0) (m : ∀ n, n < j → d n = 0)
    (ct : Converges t) (cd : Converges d)
    (h : ∀ x : ℝ, 4/5 < x → x < 1 → value t x = (x:ℂ)^p * value d ((x:ℂ)-1)) :
    ∀ x : ℝ, 1/2 < x → x < 1 → value t x = (x:ℂ)^p * value d ((x:ℂ)-1) := by
  apply extend_lens (g:=fun z => z^p * value d (z-1)) _ _ h
  · exact fun z hz => analytic l ct hz.2 (by simpa [Metric.mem_ball] using hz.1)
  · intro z hz
    have b : ‖z-1‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hz.1
    have w : z ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      left
      have a := abs_re_le_norm (z-1)
      rw [sub_re,one_re,abs_le] at a
      linarith [a.1]
    apply DifferentiableAt.mul
    · exact differentiableAt_id.cpow (differentiableAt_const p) w
    · change DifferentiableAt ℂ (value d ∘ (fun y : ℂ => y-1)) z
      apply DifferentiableAt.comp z
      · exact analytic m cd (sub_ne_zero.mpr hz.2) b
      · fun_prop

theorem residue {p : ℂ} {s t d : ℤ → ℂ} {i j k : ℤ}
    (hi : ∀ n, i < n → s n = 0) (hj : ∀ n, n < j → t n = 0)
    (hk : ∀ n, n < k → d n = 0) (h : Matches p s t d) (l : ℤ) :
    resInf 0 l s - resZero 0 l t = shift p d (-1-l) := by
  obtain ⟨ct,cd,F,dF,a,b,c⟩ := h
  let q := shift p d
  have e (r : ℂ) (nz : r ≠ 0) (t : ‖r‖ < 1) :
      HasSum (fun m => q m * r^m) ((1+r)^p * value d r) :=
    shift_sum hk p nz t (cd r nz t).hasSum
  have cq : Converges q := fun r nz t => (e r nz t).summable
  have lq := shift_zero hk p
  have match_one (x : ℝ) (u : 0 < x) (v : x < 2) (w : x ≠ 1) :
      (x:ℂ)^p * value d ((x:ℂ)-1) = value q ((x:ℂ)-1) := by
    obtain ⟨n,t⟩ := in_disc u v w
    simpa [value] using (e _ n t).tsum_eq.symm
  obtain ⟨f,df,fa,fb,fc⟩ := glue (b:=value t) (c:=fun z => value q (z-1)) dF
    (fun z hz => analytic hj ct hz.2 (by simpa [Metric.mem_ball] using hz.1))
    (fun z hz => by
      change DifferentiableAt ℂ (value q ∘ (fun w : ℂ => w-1)) z
      apply DifferentiableAt.comp z
      · exact analytic lq cq (sub_ne_zero.mpr hz.2)
          (by simpa [Metric.mem_ball,dist_eq_norm] using hz.1 : ‖z-1‖ < 1)
      · fun_prop)
    (fun x u v => (b x u v).trans (match_one x (by linarith) (by linarith) (by linarith)))
    (fun x u v => (c x u v).trans (match_one x (by linarith) (by linarith) (by linarith)))
  have R := residue_of_glue hi hj lq df
    (fun z hz => by rw [fa (outside hz)]; exact a z hz)
    (fun z n hz => by
      rw [fb (show z ∈ punctured 0 from ⟨by simpa [Metric.mem_ball] using hz,n⟩)]
      exact (ct z n hz).hasSum)
    (fun r n hr => by
      rw [fc (show 1+r ∈ punctured 1 from
        ⟨by simpa [Metric.mem_ball,dist_eq_norm] using hr,by simpa using n⟩)]
      simpa [q,value] using (cq r n hr).hasSum) 0 l
  rw [R]
  rw [resOne,finsum_eq_single _ (0:ℤ) (fun i h => by rw [cbz_zero_left',ite_eq_right h,zero_mul])]
  simp

#print axioms residue
end MonsterRoute.Channels
