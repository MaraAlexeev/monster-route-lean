import MirrorMatrix
import OrdinaryPaths
import WeightCoset

/-! For genuine factor intertwiners over a C₂-cofinite algebra,
the regular equations supply convergence and exterior continuation.
Only the two comparisons of complete matrix elements on real
intervals remain. Fractional powers of the iterate are allowed.
All complex powers use the same principal branch, including at
negative real arguments on the inner overlap. Any exchange scalar
is included in the chosen intertwiners. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Crossing
open Complex VOA VOA.Huang VOA.Huang.MatrixCoeff Channels
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def transition (p r : ℂ) (x : ℝ) : ℂ := (x:ℂ)^p * ((x:ℂ)-1)^(-r)

theorem cancel (p r : ℂ) {x : ℝ} (nz : x ≠ 0) (one : x ≠ 1) :
    transition p r x * transition (-p) (-r) x = 1 := by
  have a : (x:ℂ) ≠ 0 := by exact_mod_cast nz
  have b : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one)
  rw [transition,transition,mul_mul_mul_comm,← cpow_add _ _ a,← cpow_add _ _ b]
  simp

theorem complementary {p q r : ℂ} {s t d u v w : ℤ → ℂ}
    (a : Branch (transition p r) (transition q r) s t d)
    (b : Branch (transition (-p) (-r)) (transition (-q) (-r)) u v w) :
    FromFactors (conv s u) (conv t v) (conv d w) :=
  ⟨_,_,_,_,_,_,_,_,_,_,a,b,(fun _ l _ => cancel _ _ (by linarith) l.ne'),
    (fun _ l h => cancel _ _ (by linarith) h.ne),rfl,rfl,rfl⟩

private theorem change_chart {p r : ℂ} {s d : ℤ → ℂ} {F D : ℂ → ℂ}
    (a : Aligned p s F) (b : Aligned r d D) {x : ℝ} (nz : x ≠ 0) (one : x ≠ 1)
    (e : complete F x = complete D ((x:ℂ)-1)) :
    value s x = transition p r x * value d ((x:ℂ)-1) := by
  have z : (x:ℂ) ≠ 0 := by exact_mod_cast nz
  have n : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one)
  rw [a.read z,b.read n,e,transition,← mul_assoc,mul_assoc ((x:ℂ)^p) _ (_^r),
    ← cpow_add _ _ n,neg_add_cancel,cpow_zero,mul_one]

theorem regular_branch {p q r : ℂ} {s t d : ℤ → ℂ} {F G D : ℂ → ℂ}
    (a : Aligned p s F) (b : Aligned q t G) (e : Aligned r d D)
    (os : Regular 1 (fun i => s (-i))) (it : Regular 1 t) (cd : Regular (-1) d)
    (forward : ∀ x : ℝ, 1 < x → x < 3/2 → complete F x = complete D ((x:ℂ)-1))
    (back : ∀ x : ℝ, 1/2 < x → x < 1 → complete G x = complete D ((x:ℂ)-1)) :
    Branch (transition p r) (transition q r) s t d := by
  obtain ⟨H,h,k⟩ := os.exterior
  refine ⟨?_,?_,?_,it.converges (by simp),cd.converges (by simp),H,h,k,?_,?_⟩
  · obtain ⟨m,l,_⟩ := os
    exact ⟨-m,fun i hi => by simpa using l (-i) (by omega)⟩
  · obtain ⟨m,l,_⟩ := it
    exact ⟨m,l⟩
  · obtain ⟨m,l,_⟩ := cd
    exact ⟨m,l⟩
  · intro x l u
    have v : 1 < ‖(x:ℂ)‖ := by
      rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      exact l
    exact (k x v).tsum_eq.symm.trans (change_chart a e (by linarith) l.ne' (forward x l u))
  · exact fun x l u => change_chart b e (by linarith) u.ne (back x l u)

variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}
    {P Q R S : LWModule W}
    {B C D : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup D] [Module ℂ D]
    {T : OrdVModule W B} {U : OrdVModule W C} {V : OrdVModule W D}

/-- For a product or iterate, choose any integer translate of
the mode residue of the insertion carrying the variable power.
The remaining coefficient vanishes whenever that mode does. -/
theorem aligned {Y} (i : IsIntertwiningOperator P.isMod Q.isMod R.isMod Y)
    (p : ℂ) (d : ℤ) (e : p = P.h+Q.h-R.h+d) (F : ℂ → ℂ)
    (z : ∀ a, (∀ u v, Y a u v = 0) → F a = 0) :
    Aligned p (fun n => F (p-n-1)) F := by
  refine ⟨fun _ => rfl,fun a n => z a (weight_coset i a ?_)⟩
  rintro ⟨k,rfl⟩
  exact n ⟨d+k,by dsimp only;rw [e,Int.cast_add];ring⟩

theorem ordinary_branch (c : C2Cofinite W)
    (i : P.IsIrreducibleLW) (j : Q.IsIrreducibleLW) (k : R.IsIrreducibleLW) (l : S.IsIrreducibleLW)
    {I J K L Y Z}
    (hI : IsIntertwiningOperator P.isMod T S.isMod I)
    (hJ : IsIntertwiningOperator Q.isMod R.isMod T J)
    (hK : IsIntertwiningOperator Q.isMod U S.isMod K)
    (hL : IsIntertwiningOperator P.isMod R.isMod U L)
    (hY : IsIntertwiningOperator V R.isMod S.isMod Y)
    (hZ : IsIntertwiningOperator P.isMod Q.isMod V Z)
    {u : P.carrier} {v : Q.carrier} {x : R.carrier} {α β γ : ℂ}
    (hu : u ∈ P.isMod.weight α) (hv : v ∈ Q.isMod.weight β) (hx : x ∈ R.isMod.weight γ)
    (f : S.carrier →ₗ[ℂ] ℂ) (σ : ℂ)
    {p q r : ℂ} {s t d : ℤ → ℂ}
    (a : Aligned p s (fun n => prodCoeff I J f u v x n (σ-n)))
    (b : Aligned q t (fun n => prodCoeff K L f v u x (σ-n) n))
    (e : Aligned r d (fun n => iterCoeff Y Z f u v x n (σ-n)))
    (forward : ∀ z : ℝ, 1 < z → z < 3/2 →
      complete (fun n => prodCoeff I J f u v x n (σ-n)) z =
        complete (fun n => iterCoeff Y Z f u v x n (σ-n)) ((z:ℂ)-1))
    (back : ∀ z : ℝ, 1/2 < z → z < 1 →
      complete (fun n => prodCoeff K L f v u x (σ-n) n) z =
        complete (fun n => iterCoeff Y Z f u v x n (σ-n)) ((z:ℂ)-1)) :
    Branch (transition p r) (transition q r) s t d := by
  refine regular_branch a b e ?_ ?_ ?_ forward back
  · convert product_regular c i j k l hu hv hx f σ (σ-p+1) hI hJ using 1
    funext n
    rw [← a.1]
    push_cast
    ring_nf
  · convert product_regular c j i k l hv hu hx f σ (q-1) hK hL using 1
    funext n
    rw [← b.1]
    ring_nf
  · convert iterate_regular c i j k l hu hv hx f σ (r-1) hY hZ using 1
    funext n
    rw [← e.1]
    ring_nf

#print axioms aligned
#print axioms ordinary_branch
#print axioms complementary
end MonsterRoute.Reflection.Single.Crossing
end
