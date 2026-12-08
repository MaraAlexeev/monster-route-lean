import RoomConditions

/-! The two neutral oscillator currents and the tests of their first
three modes follow from the specified actions on this space. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)
open Gluing
variable [Fintype (glue n)] {T} {P : Neutral T} {D : Fields (glue n) (Room T)} {C : Conformal D}

theorem axis_grade (H : OnRoom T P D C) (c : Bool) :
    axisState T (Neutral.vac T P) c ∈ C.grading 1 := by
  have hv := C.vac_mem
  rw [H.vacuum] at hv
  exact H.raise c 0 _ hv

theorem axis_neutral (H : OnRoom T P D C) (hn : 1 < n) (c : Bool) :
    D.proj 0 (axisState T (Neutral.vac T P) c) = axisState T (Neutral.vac T P) c := by
  have h : Neutral.vac T P ∈ LinearMap.range (put (fiber T) (0,0)) :=
    (current_peak (fiber T) (n := n) (m := factor n)
      (by exact_mod_cast (NeZero.ne n)) (by exact_mod_cast (factor_pos hn).ne') _ _).mp
        (Neutral.peak T P (fixedTheory g).vacuum)
  obtain ⟨x,hx⟩ := h
  rw [← map_zero (axes n),← hx]
  apply H.project
  intro t ne
  change create (c,0) (put (fiber T) (0,0) x t) = 0
  rw [off_put (fiber T) (show ((0,0) : ℤ × ℤ) ≠ t from ne),map_zero]

omit [Fintype (glue n)] in
theorem neutral_live (sv : V.IsSimple) (P : Neutral T) : Neutral.vac T P ≠ 0 := by
  intro h
  have eq : (fixedTheory g).vacuum = 0 := P.inj (h.trans (map_zero P.map).symm)
  exact sv.vacuum_ne_zero (congrArg Subtype.val eq)

theorem axis_level (H : OnRoom T P D C) (sv : V.IsSimple) (hn : 1 < n) (c : Bool) :
    mode (D.Y (axisState T (Neutral.vac T P) c)) 1 (axisState T (Neutral.vac T P) c) ≠ 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have nm : (factor n:ℂ) ≠ 0 := by exact_mod_cast (factor_pos hn).ne'
  have nz : level n (factor n) c ≠ 0 := by
    unfold level
    split
    · exact mul_ne_zero (mul_ne_zero two_ne_zero nn) nm
    exact mul_ne_zero two_ne_zero nn
  have h : AtCharge T (0,0) (Neutral.vac T P) := Neutral.peak T P _
  rw [H.currents,axis_read T h _ _ _ (by decide),ite_eq_left ⟨rfl,rfl⟩]
  exact smul_ne_zero nz (neutral_live sv P)

theorem peak_at (H : OnRoom T P D C) (d : ℤ × ℤ) {p q : ℂ}
    (hp : charge (factor n) false d = p) (hq : charge (factor n) true d = q) (v : Room T) :
    rawPeak D (axisState T (Neutral.vac T P) false) (axisState T (Neutral.vac T P) true) p q v ↔
      AtCharge T d v := by
  subst p q
  exact H.peak d v

theorem split_stress (H : OnRoom T P D C) :
    P.map (fixedTheory g).conformalVector = C.ω -
      (1/(4*(n:ℂ))) • mode (D.Y (axisState T (Neutral.vac T P) false)) (-1)
        (axisState T (Neutral.vac T P) false) -
      (1/(4*(n:ℂ)*factor n)) • mode (D.Y (axisState T (Neutral.vac T P) true)) (-1)
        (axisState T (Neutral.vac T P) true) := by
  rw [H.currents, H.currents, H.stress, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]

omit [Fintype (glue n)] in
theorem extends_unit {L : A →ₗ[ℂ] Room T}
    (h : ∀ u : (orbifold (Subgroup.zpowers g)).carrier, L u.val = P.map u) :
    L V.vacuum = Neutral.vac T P := h (fixedTheory g).vacuum

omit [Fintype (glue n)] in
theorem insert_energy (hn : 1 < n) (d : ℤ × ℤ) {i j : Fin n}
    (hi : residue n d.1 = i) (hj : residue n d.2 = j)
    (x) (hx : x ∈ T.cell j i) :
    insertRow T d hi hj ((T.rows i).X.twist.YM V.conformalVector n x) =
      fixedMode T (fixedTheory g).conformalVector 1 (insertRow T d hi hj x) := by
  have h := insert_action T hn d hi hj (fixedTheory g).conformalVector 1 x hx
  rw [one_mul] at h
  exact h

/-- Concrete data still carrying the original power used to name the twist. -/
structure PairData (D : Fields (glue n) (Room T)) (C : Conformal D)
    {a : Aut V} (s : Sample a n) where
  twisted : s.carrier →ₗ[ℂ] Room T
  peak : ∀ x ∈ integral s.twist, AtCharge T (1,0) (twisted x)
  faithful : ∀ x ∈ integral s.twist, twisted x = 0 → x = 0
  act : ∀ (u : (orbifold (Subgroup.zpowers g)).carrier) k x, x ∈ integral s.twist →
    twisted (s.twist.YM u.val ((n:ℤ)*k) x) = fixedMode T u k (twisted x)
  ground : s.carrier →ₗ[ℂ] Room T
  charge : AtCharge T (1,-1) (ground s.x)
  energy : ground (s.twist.YM V.conformalVector n s.x) =
    fixedMode T (fixedTheory g).conformalVector 1 (ground s.x)
  partner : C.grading 1
  inverse : AtCharge T (-1,1) partner.val
  hit : mode (D.Y (ground s.x)) 1 partner.val ≠ 0

#print axioms axis_neutral
#print axioms axis_level
end MonsterRoute.Oscillators
end
