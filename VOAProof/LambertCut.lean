import LambertLines

/-! Cut off one arithmetic progression at an arbitrary degree. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset

def Vanish (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ g, DifferentiableOn ℂ g disc ∧ ∀ t ∈ disc, f t = g t * t^N

variable {p u N : ℕ} {s : ℂ} {f g : ℂ → ℂ}

theorem Vanish.add (a : Vanish N f) (b : Vanish N g) :
    Vanish N (fun t => f t + g t) := by
  obtain ⟨F,hF,e⟩ := a
  obtain ⟨G,hG,d⟩ := b
  exact ⟨_,hF.add hG, fun t h => by dsimp only; rw [e t h,d t h]; exact (add_mul _ _ _).symm⟩

theorem Vanish.sub (a : Vanish N f) (b : Vanish N g) :
    Vanish N (fun t => f t - g t) := by
  obtain ⟨F,hF,e⟩ := a
  obtain ⟨G,hG,d⟩ := b
  exact ⟨_,hF.sub hG, fun t h => by dsimp only; rw [e t h,d t h]; exact (sub_mul _ _ _).symm⟩

theorem Vanish.hol (a : Vanish N f) : DifferentiableOn ℂ f disc := by
  obtain ⟨F,hF,e⟩ := a
  exact (hF.mul (differentiableOn_id.pow N)).congr e

theorem Vanish.congr (a : Vanish N f) (e : ∀ t ∈ disc, g t = f t) : Vanish N g := by
  obtain ⟨F,hF,d⟩ := a
  exact ⟨F,hF,fun t h => (e t h).trans (d t h)⟩

theorem vanish_factor {k : ℕ} (le : N ≤ k) (a : DifferentiableOn ℂ f disc) :
    Vanish N (fun t => f t * t^k) := by
  refine ⟨fun t => f t * t^(k-N), a.mul (differentiableOn_id.pow _), ?_⟩
  intro t _
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel le]

theorem lambert_order (hp : 0 < p) (hu : 0 < u) (hs : ‖s‖ = 1) (le : N ≤ u) :
    Vanish N (lambert p u s) :=
  (vanish_factor le (stripped_hol hp hu hs)).congr (fun _ _ => mul_comm _ _)

theorem cut_geom (x : ℂ) (ne : 1-x ≠ 0) (k : ℕ) :
    geom x = (∑ d ∈ range k, (d:ℂ)*x^d) + x^k * (geom x + k/(1-x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ, pow_succ]
    conv_lhs => rw [ih]
    unfold geom
    field_simp
    ring

def low (u k : ℕ) (s t : ℂ) := ∑ d ∈ range k, (d:ℂ)*(s*t^u)^d

theorem lambert_low (hp : 0 < p) (hu : 0 < u) (hs : ‖s‖ = 1)
    (k : ℕ) (small : N ≤ u*k) (next : N ≤ u+p) :
    Vanish N (fun t => lambert p u s t - low u k s t) := by
  let f (t : ℂ) := s^k * (geom (s*t^u) + k/(1-s*t^u))
  have hol : DifferentiableOn ℂ f disc := by
    intro t ht
    have ne := denom_ne hs ht hu
    apply DifferentiableAt.differentiableWithinAt
    unfold f geom
    fun_prop (disch := first | exact ne | exact pow_ne_zero _ ne)
  apply ((vanish_factor small hol).add
    (lambert_order hp (show 0 < u+p by omega) hs next)).congr
  intro t ht
  rw [lambert_head hp hu hs ht, cut_geom _ (denom_ne hs ht hu) k]
  unfold low f
  rw [mul_pow, pow_mul]
  ring

#print axioms lambert_order
#print axioms lambert_low
end MonsterRoute.Torsion
