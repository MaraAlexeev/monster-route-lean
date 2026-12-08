import ShiftLift
import VOA.Moonshine.TrialityTheta

/-! Derive the selection rule from shifted momenta. Twisted Jacobi
forces equivariance once the Weyl current has the expected zero mode. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices Module Canonical

private theorem state_induct (P : FockSpace → Prop)
    (basic : ∀ q x, P (latStateGen triple q x))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ (z : ℂ) x, P x → P (z • x)) (x : FockSpace) : P x := by
  have h := (show x ∈ (⊤ : Submodule ℂ FockSpace) from trivial)
  rw [← latStateGen_span triple] at h
  induction h using Submodule.span_induction with
  | mem _ hy => obtain ⟨⟨q,a⟩,rfl⟩ := hy; exact basic q a
  | zero => exact zero
  | add x y _ _ a b => exact add x y a b
  | smul c y _ a => exact mul c y a

private theorem phase_state (q x) :
    principalShift (latStateGen triple q x) =
      charVal triple (phase zeta) x • latStateGen triple q x :=
  charLat_latStateGen triple _ (copies_pos e8_posDef 3) q x

abbrev H := hSt triple diagonal

private theorem fixed_H (i : ℕ) : H ∈ (principalShift ^ i).twistedEigenspace 30 0 := by
  apply End.mem_eigenspace_iff.mpr
  simp only [Nat.cast_zero,mul_zero,neg_zero,zero_div,Complex.exp_zero,one_smul]
  change (principalShift ^ i) H = H
  have h : principalShift H = H := by
    rw [H,hSt,phase_state]
    simp [charVal]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    change (principalShift ^ i) (principalShift H) = H
    rw [h,ih]

variable {i : ℕ} (T : TwistedModule (principalShift ^ i) 30 FockSpace)

private theorem comm (u : FockSpace) (k : ℤ) (x : FockSpace) :
    T.YM H 0 (T.YM u k x) - T.YM u k (T.YM H 0 x) = T.YM ((start 3).smul H 0 u) k x := by
  have h := T.jacobi 0 H (fixed_H i) u x 0 0 k (by simp)
  rw [finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]),
    finsum_eq_single _ (0:ℕ) (fun j ne => by
      rw [Int.cast_zero,zero_div,cbinom,Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero ne))
        (by simp),zero_div,zero_smul])] at h
  simpa [cbinom,negOnePow] using h

/-- Shifting the lattice changes the Weyl zero mode by a common scalar.
The scalar cancels out of the commutator. -/
def ShiftedZero : Prop := ∃ c : ℂ, ∀ x v,
  coordEα triple x (T.YM H 0 v) = ((F diagonal x : ℂ) + c) • coordEα triple x v

private theorem shift_eigen (z : ShiftedZero T) (u : FockSpace) (a : triple.carrier)
    (hu : (start 3).smul H 0 u = (F diagonal a : ℂ) • u)
    (k : ℤ) (v : FockSpace) (b : triple.carrier)
    (hv : ∀ x, x ≠ b → coordEα triple x v = 0)
    (x : triple.carrier) (ne : coordEα triple x (T.YM u k v) ≠ 0) :
    F diagonal x = F diagonal a + F diagonal b := by
  obtain ⟨c,h⟩ := z
  have e : T.YM H 0 v = ((F diagonal b : ℂ) + c) • v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_coordEα
    intro y
    rw [map_sub,h,map_smul]
    by_cases eq : y = b
    · rw [eq,sub_self]
    rw [hv y eq,smul_zero,smul_zero,sub_self]
  have t := comm T u k v
  rw [hu,e,map_smul,map_smul,Pi.smul_apply,LinearMap.smul_apply] at t
  have s := congrArg (coordEα triple x) t
  rw [map_sub,h,map_smul,map_smul,← sub_smul] at s
  have r := smul_left_injective ℂ ne s
  have eq : (F diagonal x : ℂ) = F diagonal a + (F diagonal b : ℂ) := by linear_combination r
  exact_mod_cast eq

theorem lift_equivariant (z : ShiftedZero T) (j : ℕ) (u : FockSpace) (k : ℤ) (v : FockSpace) :
    sectorLift j (T.YM u k v) = T.YM (principalShift u) k (sectorLift j v) := by
  induction u using state_induct with
  | zero => simp
  | add _ _ a b => simp only [map_add,Pi.add_apply,LinearMap.add_apply,a,b]
  | mul _ _ a => simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,a]
  | basic q a =>
    induction v using state_induct with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c]
    | mul _ _ b => simp only [map_smul,b]
    | basic p b =>
      have e : sectorLift j (latStateGen triple p b) = liftPhase j b • latStateGen triple p b := by
        unfold sectorLift liftPhase
        rw [LinearMap.smul_apply,LinearEquiv.coe_coe,phase_state,smul_smul,zpow_add,Units.val_mul,mul_comm]
        rfl
      rw [e,phase_state,map_smul T.YM,Pi.smul_apply,LinearMap.smul_apply,map_smul,smul_smul]
      apply sub_eq_zero.mp
      apply eq_zero_of_coordEα
      intro x
      rw [map_sub,lift_coord,map_smul]
      by_cases ne : coordEα triple x (T.YM (latStateGen triple q a) k (latStateGen triple p b)) = 0
      · rw [ne,smul_zero,smul_zero,sub_self]
      have h := shift_eigen T z _ a
        (smul_hSt_zero_latStateGen triple (copies_even e8_even 3) (copies_pos e8_posDef 3) diagonal q a)
        k _ b (fun y hy => by rw [latStateGen,coordEα_apply]; split <;> simp_all [eq_comm]) x ne
      have ph : liftPhase j x = charVal triple (phase zeta) a * liftPhase j b := by
        unfold liftPhase
        rw [h,add_assoc,zpow_add,Units.val_mul]
        rfl
      rw [ph,sub_self]

theorem selected_of_support (hi : i ≤ 30) (z : ShiftedZero T)
    (supp : WeightSupport (30-i) T.weight)
    (integral : glued (30-i) ≤ ⨆ n : ℤ, T.weight (n : ℂ)) :
    Selected principalShift T (glued (30-i)) := by
  constructor
  · intro cop
    refine le_antisymm integral (iSup_le fun n v hv => (mem_glued _ _).mpr fun x ng => ?_)
    by_contra ne
    obtain ⟨d,h⟩ := supp _ v hv x ne
    have eq : ticks (30-i) x d = 30 * n := by
      have e : (ticks (30-i) x d : ℂ) = 30 * (n : ℂ) := by rw [h]; ring
      exact_mod_cast e
    exact ng ((coprime_integral ((Nat.coprime_self_sub_left hi).mpr cop) x d).mp ⟨n,eq⟩)
  · intro _
    exact ⟨_,lift_period (30-i),lift_equivariant T z _,rotation_on_weight hi supp,lift_fixed _⟩

#print axioms lift_equivariant
#print axioms selected_of_support
end MonsterRoute.Neighbour
