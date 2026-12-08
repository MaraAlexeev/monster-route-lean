import PrimePhasesSum
import TorsionPairing
import HorizontalMeans

/-! The prime quiet residue theorem from the normalized S,T laws and
separate Fourier expansions. All series here are on τ = i + p x.
No condition is imposed on any positive trace coefficient. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

def first (r b : ZMod p) : ℂ :=
  ZMod.stdAddChar (b*r) + ZMod.stdAddChar (b*(-r)) - 2

def part (r a b : ZMod p) : C(ℝ, ℂ) :=
  ∑ d ∈ Ico 1 p, ((d : ℂ) * ZMod.stdAddChar (b*r*(d : ZMod p))) •
    wave p ((d * (r*a).val : ℕ) : ℤ)

/-- Exactly the nonpositive Fourier data of a trace row. The untwisted
row has a vacuum pole and no constant. In all other rows the axis at
weight one vanishes and the weight residue fixes each polar phase. -/
def TraceData (m : ZMod p → ℕ → ℕ) (a b : ZMod p) (F : C(ℝ, ℂ)) : Prop :=
  ∃ c : ℤ → ℂ, HasSum (fun i => c i • wave p i) F ∧ c 0 = 0 ∧
    (a = 0 → ∀ k : ℕ, 0 < k → c (-(k : ℤ)) = if k = p then 1 else 0) ∧
    (a ≠ 0 → ∀ k : ℕ, 0 < k →
      c (-(k : ℤ)) = if k < p then polar m a b k else 0)

/-- Only the indicated low terms matter in the torsion expansion.
Terms of degree at least p can occur in part and be absorbed again
in the tail. The omitted origin is represented by the zero function. -/
def SectionData (r a b : ZMod p) (G : C(ℝ, ℂ)) : Prop :=
  ∃ (v : ℂ) (R : C(ℝ, ℂ)),
    if a = 0 then Tail p (p+1) R ∧
      G = v • wave p 0 + first r b • wave p (p : ℤ) + R
    else Tail p p R ∧ G = v • wave p 0 + part r a b + part (-r) a b + R

theorem geometric_mean {m : ZMod p → ℕ → ℕ} {r a b : ZMod p} (hr : r ≠ 0) (ha : a ≠ 0)
    {F : C(ℝ, ℂ)} (f : TraceData m a b F) :
    mean (F * part r a b) = branch m r a b := by
  obtain ⟨c,hc,_,_,hn⟩ := f
  unfold part branch
  rw [Finset.mul_sum, map_sum]
  refine sum_congr rfl fun d hd => ?_
  have u : 0 < (r*a).val := Nat.pos_of_ne_zero (by simpa using mul_ne_zero hr ha)
  have pos := Nat.mul_pos (show 0 < d from (mem_Ico.mp hd).1) u
  rw [mul_smul_comm, map_smul, mean_series hc, hn ha _ pos, smul_eq_mul]
  split <;> simp [mul_comm]

theorem horizontal_mean {m : ZMod p → ℕ → ℕ} {r b : ZMod p}
    {F G : C(ℝ, ℂ)} (f : TraceData m 0 b F) (g : SectionData r 0 b G) :
    mean (F * G) = first r b := by
  obtain ⟨c,hc,hz,ho,_⟩ := f
  obtain ⟨v,R,h⟩ := g
  rw [ite_eq_left rfl] at h
  obtain ⟨t,rfl⟩ := h
  have tail := mean_tail hc t (fun k hk => by rw [ho rfl k (by omega), ite_eq_right (by omega)])
  simp only [mul_add, mul_smul_comm, map_add, map_smul, mean_series hc, neg_zero, hz,
    ho rfl p hp.out.pos, ite_true, tail, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]

theorem moving_mean {m : ZMod p → ℕ → ℕ} {r a b : ZMod p} (hr : r ≠ 0) (ha : a ≠ 0)
    {F G : C(ℝ, ℂ)} (f : TraceData m a b F) (g : SectionData r a b G) :
    mean (F * G) = branch m r a b + branch m (-r) a b := by
  have plus := geometric_mean hr ha f
  have minus := geometric_mean (neg_ne_zero.mpr hr) ha f
  obtain ⟨c,hc,hz,_,hn⟩ := f
  obtain ⟨v,R,h⟩ := g
  rw [ite_eq_right ha] at h
  obtain ⟨t,rfl⟩ := h
  have tail := mean_tail hc t (fun k hk => by
    rw [hn ha k (hp.out.pos.trans_le hk), ite_eq_right (by omega)])
  simp only [mul_add, mul_smul_comm, map_add, map_smul, mean_series hc, neg_zero, hz,
    tail, plus, minus, smul_zero, zero_add, add_zero]

/-- Each family of hypotheses concerns just one of the two functions.
In particular there is no assumption about the pairing's expansion,
residue, pole depth or multiplicity at its lowest weight. -/
structure Expansions (m : ZMod p → ℕ → ℕ) (r : ZMod p)
    (C P : ArrayFn p) where
  F : ZMod p → ZMod p → C(ℝ, ℂ)
  G : ZMod p → ZMod p → C(ℝ, ℂ)
  rows : ∀ a b x, F a b x = traceRow (C (line p x)) a b
  sections : ∀ a b x, G a b x = P (line p x) a b
  traceData : ∀ a b, TraceData m a b (F a b)
  sectionData : ∀ a b, SectionData r a b (G a b)

theorem prime_residue {m : ZMod p → ℕ → ℕ} {r : ZMod p} (hr : r ≠ 0)
    {C P : ArrayFn p} (c : SplitLaw C) (w : WeightTwo P) (e : Expansions m r C P) :
    constantTerm m r = 0 := by
  have eq := mean_zero hp.out.pos (pairing_hol c w) (pairing_S c w) (pairing_T c w)
    (∑ a, ∑ b, e.F a b * e.G a b) (by
      intro x
      simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, e.rows, e.sections, pairing])
  simp only [map_sum] at eq
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))] at eq
  unfold constantTerm
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) eq
  · exact sum_congr rfl fun b _ => (horizontal_mean (e.traceData 0 b) (e.sectionData 0 b)).symm
  · refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
    exact (moving_mean hr (mem_erase.mp ha).1 (e.traceData a b) (e.sectionData a b)).symm

theorem quiet_polar_spectrum {m : ZMod p → ℕ → ℕ} (dual : ∀ a k, m (-a) k = m a k)
    {C : ArrayFn p} (c : SplitLaw C)
    (sections : ∀ r : ZMod p, r ≠ 0 →
      ∃ P, WeightTwo P ∧ Nonempty (Expansions m r C P))
    {a : ZMod p} (ha : a ≠ 0) {k : ℕ} (pos : 0 < k) (lt : k < p) :
    m a k = if k = 1 then 1 else 0 := by
  refine forced_pole dual (fun r hr => ?_) ha pos lt
  obtain ⟨P,w,⟨e⟩⟩ := sections r hr
  exact prime_residue hr c w e

#print axioms geometric_mean
#print axioms horizontal_mean
#print axioms moving_mean
#print axioms prime_residue
#print axioms quiet_polar_spectrum
end MonsterRoute.Torsion
