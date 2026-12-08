import PrimeResidueIdentity

/-! From the ordinary split characters. A coefficient index i records
the weight 1+i/p. Only the two axes are required to have no currents.
Opposite multiplicities follow from S squared, with no reality or
rationality condition on twining functions. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

structure Characters (C : ArrayFn p) where
  dim : ZMod p → ZMod p → ℤ → ℕ
  f : ZMod p → ZMod p → C(ℝ, ℂ)
  eval : ∀ a j x, f a j x = C (line p x) a j
  series : ∀ a j, HasSum (fun i => (dim a j i : ℂ) • wave p i) (f a j)
  residue : ∀ a j i, dim a j i ≠ 0 → (i : ZMod p) = a*j
  vacuum : ∀ a j (i : ℤ), i ≤ -(p : ℤ) →
    dim a j i = if a = 0 ∧ j = 0 ∧ i = -(p : ℤ) then 1 else 0
  ordinary : ∀ j (i : ℤ), -(p : ℤ) < i → i < 0 → dim 0 j i = 0
  quiet : ∀ a j, a = 0 ∨ j = 0 → dim a j 0 = 0

namespace Characters
variable {C : ArrayFn p} (g : Characters C)

def F (a b : ZMod p) : C(ℝ, ℂ) :=
  ∑ j, ZMod.stdAddChar (b*j) • g.f a j

def coeff (a b : ZMod p) (i : ℤ) : ℂ :=
  ∑ j, ZMod.stdAddChar (b*j) * (g.dim a j i : ℂ)

def mult (a : ZMod p) (k : ℕ) : ℕ :=
  if a ≠ 0 ∧ 0 < k ∧ k < p then g.dim a (-((k : ℕ) : ZMod p) / a) (-(k : ℤ)) else 0

theorem eval_F (a b : ZMod p) (x : ℝ) :
    g.F a b x = traceRow (C (line p x)) a b := by
  simp only [F, traceRow, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, g.eval]

theorem fourier (a b : ZMod p) :
    HasSum (fun i => g.coeff a b i • wave p i) (g.F a b) := by
  have h := hasSum_sum (s := univ) fun j _ =>
    (g.series a j).const_smul (ZMod.stdAddChar (b*j))
  apply h.congr_fun
  intro i
  simp only [← mul_smul]
  exact (Finset.sum_smul (f := fun j => ZMod.stdAddChar (b*j) * (g.dim a j i : ℂ))
    (s := univ) (x := wave p i))

theorem no_constant (a b : ZMod p) : g.coeff a b 0 = 0 := by
  apply sum_eq_zero
  intro j _
  have h : g.dim a j 0 = 0 := by
    by_contra ne
    have r := g.residue a j 0 ne
    rw [Int.cast_zero, eq_comm, mul_eq_zero] at r
    exact ne (g.quiet a j r)
  simp [h]

theorem ordinary_coeff (b : ZMod p) (k : ℕ) (pos : 0 < k) :
    g.coeff 0 b (-(k : ℤ)) = if k = p then 1 else 0 := by
  unfold coeff
  by_cases lt : k < p
  · simp [fun j => g.ordinary j (-(k : ℤ)) (by omega) (by omega), lt.ne]
  have h (j) := g.vacuum 0 j (-(k : ℤ)) (by omega)
  by_cases eq : k = p
  · subst k
    simp [h]
  · simp [h,eq]

theorem moving_coeff {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) (k : ℕ) (pos : 0 < k) :
    g.coeff a b (-(k : ℤ)) = if k < p then polar g.mult a b k else 0 := by
  unfold coeff
  by_cases lt : k < p
  · rw [ite_eq_left lt, sum_eq_single (-((k : ℕ) : ZMod p) / a)]
    · simp only [mult, polar, ite_eq_left (And.intro ha (And.intro pos lt)), mul_div_assoc,
        mul_neg, neg_div]
      ring
    · intro j _ ne
      have h : g.dim a j (-(k : ℤ)) = 0 := by
        by_contra nz
        apply ne
        rw [eq_div_iff ha, mul_comm]
        simpa using (g.residue a j _ nz).symm
      simp [h]
    · simp
  · have h (j) := g.vacuum a j (-(k : ℤ)) (by omega)
    simp [h,ha,lt]

theorem trace_data (a b : ZMod p) : TraceData g.mult a b (g.F a b) :=
  ⟨g.coeff a b,g.fourier a b,g.no_constant a b,fun e => e.symm ▸ g.ordinary_coeff b,
    fun ha => g.moving_coeff ha b⟩

theorem reverse_row (c : SplitLaw C) (a : ZMod p) : g.F (-a) 0 = g.F a 0 := by
  ext x
  rw [eval_F,eval_F]
  have hz := line_mem p x
  have h := congrArg (fun f => traceRow f a 0) (c.S _ (invert_mem hz))
  simpa only [inv_neg, inv_inv, neg_neg, c.S _ hz, row_S, neg_zero] using h.symm

theorem opposite_mult (c : SplitLaw C) (a : ZMod p) (k : ℕ) :
    g.mult (-a) k = g.mult a k := by
  by_cases ok : a ≠ 0 ∧ 0 < k ∧ k < p
  · obtain ⟨ha,pos,lt⟩ := ok
    have h := mean_series (g.fourier (-a) 0) (k : ℤ)
    rw [g.reverse_row c, mean_series (g.fourier a 0), g.moving_coeff ha _ k pos,
      g.moving_coeff (neg_ne_zero.mpr ha) _ k pos, ite_eq_left lt, ite_eq_left lt] at h
    simpa [polar] using h.symm
  · simp [mult,ok]

/-- This hypothesis is independent of the characters. It asks for the
torsion functions with their modular laws and separate low coefficients. -/
def SectionsExist (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ r : ZMod p, r ≠ 0 → ∃ (P : ArrayFn p) (G : ZMod p → ZMod p → C(ℝ, ℂ)),
    WeightTwo P ∧ (∀ a b x, G a b x = P (line p x) a b) ∧
      ∀ a b, SectionData r a b (G a b)

theorem depth (c : SplitLaw C) (aux : SectionsExist p)
    {a : ZMod p} (ha : a ≠ 0) {k : ℕ} (pos : 0 < k) (lt : k < p) :
    g.dim a (-(k : ZMod p)/a) (-(k : ℤ)) = if k = 1 then 1 else 0 := by
  have h : g.mult a k = if k = 1 then 1 else 0 := by
    refine quiet_polar_spectrum (g.opposite_mult c) c ?_ ha pos lt
    intro r hr
    obtain ⟨P,G,w,ev,s⟩ := aux r hr
    exact ⟨P,w,⟨⟨g.F,G,g.eval_F,ev,g.trace_data,s⟩⟩⟩
  simpa [mult,ha,pos,lt] using h

/-- Every nonidentity twist has its simple pole exactly at depth one.
There is no other negative term anywhere in its row. -/
theorem all_negative (c : SplitLaw C) (aux : SectionsExist p)
    {a : ZMod p} (ha : a ≠ 0) (j : ZMod p) (k : ℕ) (pos : 0 < k) :
    g.dim a j (-(k : ℤ)) = if k = 1 ∧ j = -1/a then 1 else 0 := by
  by_cases lt : k < p
  · by_cases eq : j = -(k : ZMod p)/a
    · subst j
      rw [g.depth c aux ha pos lt]
      by_cases e : k = 1 <;> simp [e]
    · have dz : g.dim a j (-(k : ℤ)) = 0 := by
        by_contra ne
        apply eq
        rw [eq_div_iff ha,mul_comm]
        simpa using (g.residue a j _ ne).symm
      rw [dz]
      by_cases e : k = 1
      · subst k
        simpa using (show j ≠ -(1 : ZMod p)/a by simpa using eq)
      · simp [e]
  · have := hp.out.one_lt
    rw [g.vacuum a j _ (by omega)]
    simp [ha,show k ≠ 1 by omega]

end Characters
#print axioms Characters.depth
#print axioms Characters.all_negative
#print axioms Characters.trace_data
#print axioms Characters.opposite_mult
end MonsterRoute.Torsion
