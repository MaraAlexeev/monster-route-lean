import ShiftRealization

/-! Passing a creation operator through the shift introduces exactly
one scalar correction. We prove it directly from the logarithmic
derivative recurrence, without an infinite operator exponential. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.Moonshine

def osc (a : triple.carrier) (m : ℤ) : End ℂ FockSpace :=
  mode ((V).Y (hSt triple a)) m

theorem osc_state (a b : triple.carrier) (m : ℤ) (ne : m ≠ 0) (p) :
    osc a m (mkEα triple b p) = mkEα triple b (chargeOsc triple a m p) :=
  lattice_nonzero_mode triple (copies_even e8_even 3) (copies_pos e8_posDef 3) a b p m ne

theorem osc_comm (a : triple.carrier) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (x) :
    osc diagonal m (osc a (-(r:ℤ)) x) =
      osc a (-(r:ℤ)) (osc diagonal m x) +
        (if m = r then (F diagonal a : ℂ) * m else 0) • x := by
  suffices osc diagonal m ∘ₗ osc a (-(r:ℤ)) - osc a (-(r:ℤ)) ∘ₗ osc diagonal m =
      (if m = r then (F diagonal a : ℂ) * m else 0) • (LinearMap.id : End ℂ FockSpace) from by
    have t := LinearMap.congr_fun this x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply] at t
    exact (sub_eq_iff_eq_add'.mp t)
  refine LinearMap.ext_on_range (latStateGen_span triple) fun ⟨p,b⟩ => ?_
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.id_apply]
  change osc diagonal m (osc a (-(r:ℤ)) (mkEα triple b p)) -
    osc a (-(r:ℤ)) (osc diagonal m (mkEα triple b p)) = _ • mkEα triple b p
  have t := LinearMap.congr_fun (chargeOsc_comm triple (copies_pos e8_posDef 3)
    diagonal a m (-(r:ℤ))) p
  simp only [LinearMap.sub_apply,End.mul_apply,LinearMap.smul_apply,LinearMap.id_apply,
    show ((m:ℤ) + -(r:ℤ) = 0) = (m = r) by simp [add_neg_eq_zero],Int.cast_natCast] at t
  rw [osc_state _ _ _ (by omega),osc_state _ _ _ (by omega),osc_state _ _ _ (by omega),
    osc_state _ _ _ (by omega),← map_sub,t,map_smul]

def factor (j m : ℕ) : ℂ := (-1:ℂ)^(m+1) * j / 30

def B (j m : ℕ) : End ℂ FockSpace := factor j m • osc diagonal m

theorem euler (j n : ℕ) (x) :
    (n:ℂ) • coeff j n x =
      ∑ k ∈ Finset.range n, B j (n-k) (coeff j k x) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff,LinearMap.smul_apply,smul_smul, Nat.cast_succ,
      mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),one_smul,
      LinearMap.sum_apply,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply,LinearMap.comp_apply,B,LinearMap.smul_apply,factor,
      Int.natCast_sub (Nat.le_of_lt k.isLt),
      show n.succ-k.val+1 = n+2-k.val by omega]
    rfl

theorem B_comm (j : ℕ) (a : triple.carrier) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (x) :
    B j m (osc a (-(r:ℤ)) x) =
      osc a (-(r:ℤ)) (B j m x) +
        (if m = r then (r:ℂ) • (factor j r * F diagonal a) • x else 0) := by
  rw [B,LinearMap.smul_apply,LinearMap.smul_apply,osc_comm a m r hm hr,smul_add,map_smul]
  split
  · subst m
    rw [smul_smul,smul_smul]
    congr 2
    ring
  · simp


private theorem tail_sum (j n r : ℕ) (c : ℂ) (x) :
    (∑ k ∈ Finset.range n, B j (n-k)
      (if r ≤ k then c • coeff j (k-r) x else 0)) =
      (n-r : ℕ) • c • coeff j (n-r) x := by
  rcases le_or_gt r n with le|lt
  · conv_lhs => rw [show n = r+(n-r) by omega,Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range r) (fun k hk => by
      rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hk)),map_zero]),zero_add]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_comm,euler,Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega),map_smul,show r+(n-r)-(r+k) = n-r-k by omega,
      Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le lt.le,zero_smul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right (by have := Finset.mem_range.mp hk; omega),map_zero]

theorem creation (j : ℕ) (a : triple.carrier) (r : ℕ) (hr : 0 < r) (x) (n : ℕ) :
    coeff j n (osc a (-(r:ℤ)) x) =
      osc a (-(r:ℤ)) (coeff j n x) +
      if r ≤ n then (factor j r * F diagonal a) • coeff j (n-r) x else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      simp [coeff,hr.ne']
    apply smul_right_injective _ (show (n:ℂ) ≠ 0 from by exact_mod_cast z)
    simp only
    rw [euler,smul_add,← map_smul,euler,map_sum]
    let c := factor j r * F diagonal a
    have e : (∑ k ∈ Finset.range n, B j (n-k) (coeff j k (osc a (-(r:ℤ)) x))) =
        ∑ k ∈ Finset.range n,
          ((osc a (-(r:ℤ)) (B j (n-k) (coeff j k x)) +
           (if n-k = r then (r:ℂ) • c • coeff j k x else 0)) +
           B j (n-k) (if r ≤ k then c • coeff j (k-r) x else 0)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have lt := Finset.mem_range.mp hk
      rw [ih k lt,map_add,B_comm _ _ _ _ (by omega) hr]
    rw [e,Finset.sum_add_distrib,Finset.sum_add_distrib,tail_sum,add_assoc]
    congr 1
    by_cases le : r ≤ n
    · rw [Finset.sum_eq_single (n-r) (fun k hk ne => by
        have := Finset.mem_range.mp hk
        rw [ite_eq_right (by omega)]) (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
        ite_eq_left (by omega),ite_eq_left le,← Nat.cast_smul_eq_nsmul ℂ,
        ← add_smul,Nat.cast_sub le,add_sub_cancel]
    · rw [Finset.sum_eq_zero (fun k _ => by rw [ite_eq_right (by omega)]),
        ite_eq_right le,Nat.sub_eq_zero_of_le (by omega),zero_smul,zero_add,smul_zero]

#print axioms creation
end MonsterRoute.Neighbour.Li
