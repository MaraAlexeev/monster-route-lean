import AssembleModes
import MovingTranslation

/-! A coefficient outside the nonnegative integral output weights is zero.
This includes the boundary term in the lowering identity. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}




open Classical in
def readAt (f : ℕ → A) (q : ℂ) : A :=
  if e : ∃ d : ℕ, q = d then f e.choose else 0

omit [Module ℂ A] in
theorem read_nat (f : ℕ → A) (d : ℕ) : readAt f d = f d := by
  have e : ∃ j : ℕ, (d:ℂ) = j := ⟨d,rfl⟩
  rw [readAt,dite_eq_left e,(Nat.cast_injective (R := ℂ) e.choose_spec).symm]

omit [Module ℂ A] in
theorem read_none (f : ℕ → A) {q : ℂ} (h : ¬ ∃ d : ℕ, q = d) : readAt f q = 0 := by
  rw [readAt,dite_eq_right h]

omit [Module ℂ A] in
theorem read_prev (f : ℕ → A) (q : ℂ) :
    readAt (previous f) q = readAt f (q-1) := by
  by_cases e : ∃ d : ℕ, q = d
  · obtain ⟨d,rfl⟩ := e
    rw [read_nat]
    cases d with
    | zero =>
      rw [previous,read_none]
      push Not
      intro d h
      have t := congrArg Complex.re h
      simp at t
      linarith [show (0:ℝ) ≤ d by positivity]
    | succ d => simp [previous,read_nat]
  rw [read_none _ e,read_none]
  rintro ⟨d,h⟩
  exact e ⟨d+1,by push_cast; linear_combination h⟩

theorem read_mode {D : ℕ} (pn : 0 < n) (pd : 0 < D) (f : Graded s B)
    {m h y x} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h)
    {k : ℤ} (base : (k:ℂ)/n = h-m-1) (p : ℤ) :
    modes W s D f p y x =
      readAt (fun d => f m h k d y x) ((m:ℂ)+h-(p:ℂ)/D-1) := by
  have nd : (D:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  by_cases e : ∃ d : ℕ, (m:ℂ)+h-(p:ℂ)/D-1 = d
  · obtain ⟨d,eq⟩ := e
    rw [eq,read_nat]
    exact mode_eq pn pd f my wx (k := k) (d := d) ⟨base,by
      rw [mul_comm,← div_eq_iff nd]
      linear_combination -eq⟩
  rw [read_none _ e]
  apply mode_zero f my wx
  rintro ⟨j,d⟩ ⟨_,eq⟩
  apply e
  refine ⟨d,?_⟩
  rw [eq,mul_div_cancel_left₀ _ nd]
  ring

theorem read_derivative (f v : ℕ → A) (m h : ℂ)
    (eq : ∀ d : ℕ, v d = ((d:ℂ)-m-h) • f d) (q : ℂ) :
    readAt v q = (q-m-h) • readAt f q := by
  by_cases e : ∃ d : ℕ, q = d
  · obtain ⟨d,rfl⟩ := e
    rw [read_nat,read_nat,eq]
  rw [read_none _ e,read_none _ e,smul_zero]

theorem read_translation (f v : ℕ → A) (D : End ℂ A) (m h : ℂ)
    (eq : ∀ d : ℕ, v d = D (previous f d) - ((d:ℂ)-m-h) • f d) (q : ℂ) :
    readAt v q = D (readAt f (q-1)) - (q-m-h) • readAt f q := by
  rw [← read_prev]
  by_cases e : ∃ d : ℕ, q = d
  · obtain ⟨d,rfl⟩ := e
    rw [read_nat,read_nat,read_nat,eq]
  rw [read_none _ e,read_none _ e,read_none _ e,map_zero,smul_zero,sub_self]

theorem read_lower (f u v : ℕ → A) (L : End ℂ A) (m h : ℂ)
    (z : L (f 0) = 0)
    (eq : ∀ d : ℕ, L (f (d+1)) = (m-h+d) • f d + u d + v d) (q : ℂ) :
    L (readAt f (q+1)) = (m-h+q) • readAt f q + readAt u q + readAt v q := by
  by_cases e : ∃ d : ℕ, q = d
  · obtain ⟨d,rfl⟩ := e
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,read_nat,read_nat,read_nat,read_nat,eq]
  rw [read_none _ e,read_none _ e,read_none _ e,smul_zero,add_zero,add_zero]
  by_cases t : ∃ d : ℕ, q+1 = d
  · obtain ⟨d,hd⟩ := t
    rw [hd,read_nat]
    cases d with
    | zero => exact z
    | succ d => exact False.elim (e ⟨d,by push_cast at hd; linear_combination hd⟩)
  rw [read_none _ t,map_zero]

#print axioms read_mode
#print axioms read_lower
end MonsterRoute.PowerSectors.Desc
end
