import PrimeCharacterDepth
import LatticeModel

/-! Supply the auxiliary functions for every prime. The final result
concerns ordinary split characters. There is no assumption about torsion
values, residues of products, or polar multiplicities of opposite rows. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

def restriction (r a b : ZMod p) : C(ℝ, ℂ) :=
  ⟨fun x => sectionP r (line p x) a b, by
    apply (section_hol r a b).continuousOn.comp_continuous
    · unfold line; fun_prop
    · exact line_mem p⟩

theorem part_low (r a b : ZMod p) (x : ℝ) :
    part r a b x = low (r*a).val p (ZMod.stdAddChar (r*b)) (nome p (line p x)) := by
  simp only [part, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    wave_eval hp.out.pos, low]
  rw [sum_Ico_eq_sub _ (show 1 ≤ p from hp.out.pos), sum_range_one, Nat.cast_zero,
    zero_mul, zero_mul, sub_zero]
  apply sum_congr rfl
  intro d _
  rw [mul_pow, ← map_nsmul_eq_pow, nsmul_eq_mul, ← pow_mul,
    show (d:ZMod p)*(r*b) = b*r*d by ring, Nat.mul_comm d, mul_assoc]

theorem vanish_tail {N : ℕ} {f : ℂ → ℂ} (h : Vanish N f)
    {R : C(ℝ, ℂ)} (eq : ∀ x, R x = f (nome p (line p x))) : Tail p N R := by
  obtain ⟨g,hg,e⟩ := h
  exact wave_tail hp.out.pos hg fun x =>
    (eq x).trans (e _ (nome_mem hp.out.pos (line_mem p x)))

theorem restriction_data {r : ZMod p} (hr : r ≠ 0) (a b : ZMod p) :
    SectionData r a b (restriction r a b) := by
  let c := center (r*a).val (r*b)
  have ev (x : ℝ) : restriction r a b x =
      model p (r*a).val (ZMod.stdAddChar (r*b)) (ZMod.stdAddChar (-(r*b))) c
        (nome p (line p x)) := lattice_model (line_mem p x) (r*a).val_lt (r*b)
  have zero (x : ℝ) : wave p 0 x = 1 := by simp [wave,freq]
  refine ⟨c, ?_⟩
  by_cases ha : a = 0
  · refine ⟨restriction r a b - (c • wave p 0 + first r b • wave p (p:ℤ)), ?_⟩
    rw [ite_eq_left ha]
    refine ⟨?_, by abel⟩
    apply vanish_tail (model_center hp.out.pos (phase_norm (r*b)) (phase_norm (-(r*b))) c)
    intro x
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, zero, mul_one, wave_eval hp.out.pos, ev,
      first, mul_neg, mul_comm b r]
    rw [ha,mul_zero,ZMod.val_zero]
  · refine ⟨restriction r a b - (c • wave p 0 + part r a b + part (-r) a b), ?_⟩
    rw [ite_eq_right ha]
    refine ⟨?_, by abel⟩
    have pos : 0 < (r*a).val := Nat.pos_of_ne_zero (by simpa using mul_ne_zero hr ha)
    apply vanish_tail (model_moving hp.out.pos pos (r*a).val_lt
      (phase_norm (r*b)) (phase_norm (-(r*b))) c)
    intro x
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, zero, mul_one, ev, part_low, neg_mul, ZMod.neg_val, ite_eq_right (mul_ne_zero hr ha)]

theorem torsion_sections : Characters.SectionsExist p := by
  intro r hr
  exact ⟨sectionP r, restriction r, section_weight r (section_hol r),
    fun _ _ _ => rfl, restriction_data hr⟩

/-- At a prime, if both axes are quiet then every nonidentity twist has
lowest weight 1-1/p with multiplicity one and no other weight below one. -/
theorem quiet_prime {C : ArrayFn p} (g : Characters C) (c : SplitLaw C)
    {a : ZMod p} (ha : a ≠ 0) (j : ZMod p) (k : ℕ) (pos : 0 < k) :
    g.dim a j (-(k : ℤ)) = if k = 1 ∧ j = -1/a then 1 else 0 :=
  g.all_negative c torsion_sections ha j k pos

#print axioms restriction_data
#print axioms torsion_sections
#print axioms quiet_prime
end MonsterRoute.Torsion
