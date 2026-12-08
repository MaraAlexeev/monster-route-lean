import MoveJets

/-! Two changes of expansion centre for a triple product. The functions
below are arrays of coefficients. Their values can be vectors. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


theorem scale (a s c : ℂ) (f : ℕ → M) :
    J a s (fun i => c • f i) = c • J a s f := by
  rw [J,J,smul_finsum]
  exact finsum_congr fun i => smul_comm _ _ _

theorem sign (a : ℂ) (f : ℕ → M) :
    J a 1 (fun i => (-1:ℂ)^i • f i) = J a (-1) f := by
  simp only [J,one_pow,mul_one,mul_smul]

theorem leading (a s : ℂ) {f : ℕ → M} (vanish : ∀ i, 0 < i → f i = 0) :
    J a s f = f 0 := by
  rw [J,finsum_eq_single _ 0]
  · simp [cbinom]
  exact fun i hi => by simp [vanish i (Nat.pos_of_ne_zero hi)]

theorem sub (a s : ℂ) (f g : ℕ → M) (d : ℕ)
    (hf : ∀ i ≥ d, f i = 0) (hg : ∀ i ≥ d, g i = 0) :
    J a s (fun i => f i - g i) = J a s f - J a s g := by
  rw [box _ _ _ d (fun i hi => by rw [hf i hi,hg i hi,sub_self]),box _ _ _ d hf,box _ _ _ d hg]
  simp only [smul_sub,sum_sub_distrib]

/-- The iterate first expands (a-c)^A about b. The two powers of
b-c then combine. The second argument records the collision order
of a and b. The first counts the total increment at a and b. -/
theorem inner (A B α : ℂ) (F : ℕ → ℕ → M) {d : ℕ} (cut : Boxed d F) :
    J A (-1) (fun i => J B (-1) (fun j => J (α+i) 1 (fun r => F (i+j) r))) =
      J A (-1) (fun p => J α 1 (fun r =>
        J (A-p+B) (-1) (fun b => F (p+b) (p+r)))) := by
  trans J A (-1) (fun i => J (α+i) 1 (fun r => J B (-1) (fun j => F (i+j) r)))
  · refine congr fun i => swap _ _ _ _ (F := fun j r => F (i+j) r)
      (d := d) (fun j r h => cut _ _ (by omega))
  rw [up A α (-1) 1 (F := fun i r => J B (-1) (fun j => F (i+j) r)) (d := d)
    (fun i r h => by simp only [show ∀ j, F (i+j) r = 0 from fun _ => cut _ _ (by omega),zero]),mul_one]
  refine congr fun p => ?_
  rw [swap (A-p) (-1) α 1
    (F := fun b r => J B (-1) (fun j => F (p+b+j) (p+r))) (d := d)
    (fun b r h => by simp only [show ∀ j, F (p+b+j) (p+r) = 0 from fun _ => cut _ _ (by omega),zero])]
  refine congr fun r => ?_
  rw [split _ _ _ _ d (fun b hb => cut _ _ (by omega))]
  simp only [add_assoc]

/-- Expand the factor (a-b)^l at c=a, then combine its remaining
power with (b-c)^B. The second argument of F counts derivatives
at the collision of a and c. -/
theorem outer (l B α : ℂ) (F : ℕ → ℕ → M) {d : ℕ} (cut : Boxed d F) :
    J l (-1) (fun i => J (l-i+α) 1 (fun r => J B (-1) (fun j => F (i+j) r))) =
      J l 1 (fun p => J α 1 (fun r =>
        J (l-p+B) (-1) (fun b => F b (p+r)))) := by
  rw [down l α (-1) 1 (F := fun i r => J B (-1) (fun j => F (i+j) r)) (d := d)
    (fun i r h => by simp only [show ∀ j, F (i+j) r = 0 from fun _ => cut _ _ (by omega),zero])]
  refine congr fun p => ?_
  rw [swap (l-p) (-1) α 1
    (F := fun b r => J B (-1) (fun j => F (b+j) (p+r))) (d := d)
    (fun b r h => by simp only [show ∀ j, F (b+j) (p+r) = 0 from fun _ => cut _ _ (by omega),zero])]
  refine congr fun r => ?_
  rw [split _ _ _ _ d (fun b hb => cut _ _ (by omega))]

#print axioms inner
#print axioms outer
end MonsterRoute.Fractional.Jet
end
