import StripLift
import LambertModel

/-! Identify the lattice-defined section with its holomorphic disk model.
Uniqueness of a sum is applied after pairing whole lines. No rearrangement
of a conditionally convergent two-dimensional Eisenstein sum is needed. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex
variable {p : ℕ} [hp : Fact p.Prime]

def center (u : ℕ) (v : ZMod p) :=
  ((if u = 0 then stripSum ((v.val:ℂ)/p) else 0) - stripSum 0) / normalizer

theorem off_center {z : ℂ} (hz : z ∈ upper) {u : ℕ} (lt : u < p) (v : ZMod p) :
    let w := ((u:ℂ)*z+v.val)/p
    let t := nome p z
    (latticeSum z w - (stripSum w - stripSum 0)) / normalizer =
      lambert p (p-u) (ZMod.stdAddChar (-v)) t + lambert p (u+p) (ZMod.stdAddChar v) t -
        (lambert p p 1 t + lambert p p 1 t) := by
  dsimp only
  have pos := hp.out.pos
  have ht := nome_mem pos hz
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have a := lambert_sum pos (Nat.sub_pos_of_lt lt) (phase_norm (-v)) ht
  have b := lambert_sum pos (show 0 < u+p by omega) (phase_norm v) ht
  have d := lambert_sum pos pos (norm_one (α := ℂ)) ht
  apply ((paired_lines hz (((u:ℂ)*z+v.val)/p)).div_const normalizer).unique
  apply ((a.add b).sub (d.add d)).congr_fun
  intro m
  have A := strip_lift (p := p) hz (show 0 < p-u+p*m by omega) (-(v.val:ℤ))
  have B := strip_lift (p := p) hz (show 0 < u+p+p*m by omega) (v.val:ℤ)
  have D := strip_lift (p := p) hz (show 0 < p+p*m by omega) 0
  simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_add,
    Nat.cast_sub lt.le, Nat.cast_mul] at A B
  simp only [Int.cast_zero, AddChar.map_zero_eq_one, Nat.cast_add, Nat.cast_mul] at D
  rw [show ((p:ℂ)-u+p*m)*z + -(v.val:ℂ) =
    p*(((m:ℂ)+1)*z-((u:ℂ)*z+v.val)/p) by field_simp; ring,
    mul_div_cancel_left₀ _ nz] at A
  rw [show ((u:ℂ)+p+p*m)*z + v.val =
    p*(((m:ℂ)+1)*z+((u:ℂ)*z+v.val)/p) by field_simp; ring,
    mul_div_cancel_left₀ _ nz] at B
  rw [show ((p:ℂ)+p*m)*z + 0 = p*(((m:ℂ)+1)*z) by ring,
    mul_div_cancel_left₀ _ nz] at D
  rw [← A, ← B, ← D]
  ring

theorem lattice_model {z : ℂ} (hz : z ∈ upper) {u : ℕ} (lt : u < p) (v : ZMod p) :
    latticeSum z (((u:ℂ)*z+v.val)/p) / normalizer =
      model p u (ZMod.stdAddChar v) (ZMod.stdAddChar (-v)) (center u v) (nome p z) := by
  have e := off_center hz lt v
  dsimp only at e
  unfold model center
  by_cases hu : u = 0
  · subst u
    simp only [ite_true, Nat.cast_zero, zero_mul, zero_add] at e ⊢
    linear_combination e
  · simp only [ite_eq_right hu]
    rw [lambert_head hp.out.pos (Nat.pos_of_ne_zero hu) (phase_norm v) (nome_mem hp.out.pos hz)]
    have s := strip_lift (p := p) hz (Nat.pos_of_ne_zero hu) (v.val:ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at s
    linear_combination e + s

theorem section_hol (r a b : ZMod p) :
    DifferentiableOn ℂ (fun z => sectionP r z a b) upper := by
  have h := model_hol hp.out.pos (r*a).val_lt (phase_norm (r*b)) (phase_norm (-(r*b)))
    (center (r*a).val (r*b))
  have n : DifferentiableOn ℂ (nome p) upper := by unfold nome; fun_prop
  exact (h.comp n (fun _ hz => nome_mem hp.out.pos hz)).congr
    (fun _ hz => lattice_model hz (r*a).val_lt (r*b))

#print axioms off_center
#print axioms lattice_model
#print axioms section_hol
end MonsterRoute.Torsion
