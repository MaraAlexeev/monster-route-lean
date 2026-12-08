import PairVector
import ZeroTwist
import ResidueBounds

/-! The ordered identity on the entire numerator grid. If the sum
of the mode numbers is nonintegral then both sides vanish by degree. -/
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


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

theorem off_total {a t c : ℤ} {y w : B} {u : A}
    (ay : y ∈ W.grading a) (tw : w ∈ W.grading t) (cu : u ∈ V.grading c)
    {m q : ℤ} (off : ¬ (n:ℤ) ∣ m+q) :
    Z.val ((m:ℂ)/n) y (O.val ((q:ℂ)/n) w u) = 0 := by
  have wt := return_weight Z ay (outgoing_weight O tw cu ((q:ℂ)/n)) ((m:ℂ)/n)
  have miss : ∀ d : ℤ, (d:ℂ) ≠ (a:ℂ)+((t:ℂ)+c-q/n-1)-m/n-1 := by
    intro d eq
    apply off
    refine ⟨a+t+c-d-2,?_⟩
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    field_simp at eq
    have e : (m:ℂ)+q = n*((a:ℂ)+t+c-d-2) := by linear_combination eq
    exact_mod_cast e
  rwa [adjWeight_eq_bot V miss,Submodule.mem_bot] at wt

theorem ordered_grid {a t c : ℤ} {y w : B} {u : A}
    (ay : y ∈ W.grading a) (tw : w ∈ W.grading t) (cu : u ∈ V.grading c)
    (l K q : ℤ)
    (law : ∀ p : ℤ,
      J l (-1) (fun i => Z.val ((K:ℂ)/n+l-i) y (O.val (p-(K:ℂ)/n+i) w u)) =
      J ((K:ℂ)/n) 1 (fun i => V.smul (R (W.smul y (l+i) w)) (p-i) u)) :
    J l (-1) (fun i => Z.val (((l*n+K-i*n:ℤ):ℂ)/n) y (O.val (((q+i*n:ℤ):ℂ)/n) w u)) =
      J ((K:ℂ)/n) 1 (fun i => padded V n (R (W.smul y (l+i) w)) (K+q-i*n) u) := by
  let _ : NeZero n := ⟨pos.ne'⟩
  by_cases total : (n:ℤ) ∣ K+q
  · obtain ⟨p,hp⟩ := total
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have e : (q:ℂ)/n = p-(K:ℂ)/n := by
      rw [show q = p*(n:ℤ)-K by linear_combination hp]
      push_cast
      rw [sub_div,mul_div_cancel_right₀ _ nn]
    refine Eq.trans ?_ ((law p).trans ?_)
    · refine Jet.congr fun i => ?_
      rw [show l*(n:ℤ)+K-i*n = K+(l-i)*n by ring,Residue.shift_ratio,Residue.shift_ratio,
        Int.cast_sub,Int.cast_natCast,e,← add_sub_assoc]
    refine Jet.congr fun i => ?_
    rw [hp,show (n:ℤ)*p-i*n = (p-i)*n by ring,padded_at pos]
    rfl
  have miss (d : ℤ) : ¬ (n:ℤ) ∣ K+q+d*n := fun h =>
    total (by simpa using dvd_sub h (dvd_mul_left (n:ℤ) d))
  refine Eq.trans ?_ ((Jet.zero (M := A) (l:ℂ) (-1)).trans ((Jet.zero ((K:ℂ)/n) 1).symm.trans ?_))
  · refine Jet.congr fun i => off_total Z O ay tw cu ?_
    rw [show l*(n:ℤ)+K-i*n+(q+i*n) = K+q+l*n by ring]
    exact miss l
  refine Jet.congr fun i => ?_
  rw [show K+q-i*(n:ℤ) = K+q+(-(i:ℤ))*n by ring,padded_off _ (miss _),LinearMap.zero_apply]

#print axioms ordered_grid
end MonsterRoute.PowerSectors.Desc
end
