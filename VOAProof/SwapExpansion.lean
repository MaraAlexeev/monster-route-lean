import SkewPair
import DescendantChange

/-! The skew expansion can stop as soon as the *test functional*
kills all further translations. The bound need not depend on the
other two inputs. -/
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


open VOA.LogTensor VOA.LogSkew
variable {C M : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    {R : VertexOperatorAlgebra C} {U : WeakModule R A} {X : WeakModule R M} {T : WeakModule R B}

theorem skew_expansion (Y : LogIntertwiningOperator U X T) (p : ℤ) {v x}
    (plain : ∀ q k, Y.val q (k+1) v x = 0) (q : ℂ)
    (f : B →ₗ[ℂ] ℂ) (J : ℕ) (kill : ∀ j ≥ J, ∀ y, f ((Lm1 T ^ j) y) = 0) :
    f ((omegaEquiv U X T p Y).val q 0 x v) =
      omegaPhase p q • ∑ j ∈ range J, coeff j • f ((Lm1 T ^ j) (Y.val (q+j) 0 v x)) := by
  obtain ⟨K,hK⟩ := Y.property.truncation v x q
  rw [skew_plain Y p plain,Y.property.skewK_eq_sum _ _ _ _ _ (max J K.toNat)
    (fun j hj => by simpa using hK j (by omega) 0),map_smul,map_sum]
  simp only [map_smul,show ∀ j, sc j = coeff j by
    intro j; rw [sc,coeff,div_eq_mul_inv,mul_comm]]
  congr 1
  symm
  apply sum_subset (range_mono (le_max_left J K.toNat))
  intro j _ hj
  rw [kill j (by simp only [mem_range] at hj; omega),smul_zero]

/-- Opposite branches cancel. The two remaining signs cancel the
output translation sign and supply the twist descendant sign. -/
theorem signs (p m : ℤ) (h : ℂ) (d l t : ℕ) :
    omegaPhase (-p-1) ((m:ℂ)+h-d-1) *
        omegaPhase p (h-m-1+d-l-t) * (-1:ℂ)^l = (-1:ℂ)^t := by
  have shift (q : ℂ) (j : ℕ) : omegaPhase p (q-j) = (-1:ℂ)^j * omegaPhase p q := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := omegaPhase_succ p (q-((j+1:ℕ):ℂ))
      rw [show q-((j+1:ℕ):ℂ)+1 = q-j by push_cast; ring,ih] at e
      rw [pow_succ,show omegaPhase p (q-((j+1:ℕ):ℂ)) = -((-1:ℂ)^j * omegaPhase p q) by
        rw [e,neg_neg]]
      ring
  have unit : omegaPhase (-p-1) ((m:ℂ)+h-d-1) * omegaPhase p (h-m-1+d) = 1 := by
    rw [omegaPhase,omegaPhase,← Complex.exp_add,Complex.exp_eq_one_iff]
    refine ⟨(2*p+1)*(m-d),?_⟩
    push_cast
    ring
  rw [shift,shift]
  have sq : ((-1:ℂ)^l)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination ((-1:ℂ)^t * ((-1:ℂ)^l)^2) * unit + ((-1:ℂ)^t) * sq

#print axioms skew_expansion
#print axioms signs
end MonsterRoute.PowerSectors.Desc
end
