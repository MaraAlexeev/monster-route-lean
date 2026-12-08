import FractionalIterate
import PlusModules

/-! For one pair of insertions on one ordinary module vector, all
product coefficients span exactly the iterate coefficients. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra Module Fractional
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : OrdVModule V M)
    (u v : A) (x : M) (S : Submodule ℂ M)

private theorem triangular (l k q : ℤ) (m : ℕ)
    (a : ∀ n, k ≤ n → T.act u n x = 0)
    (b : ∀ i : ℕ, m+1 ≤ i → T.act v (q+i) x = 0)
    (c : ∀ i : ℕ, m+1 ≤ i → V.smul u (l+i) v = 0) :
    T.act u (l+k) (T.act v q x) =
      (∑ i ∈ Finset.range (m+1), cbinom (k:ℂ) i • T.act (V.smul u (l+i) v) (k+q-i) x) -
      ∑ i ∈ Finset.range m, coeff l (i+1) •
        T.act u (l+k-(↑(i+1:ℕ):ℤ)) (T.act v (q+(↑(i+1:ℕ):ℤ)) x) := by
  have h : u ∈ (1 : Aut V).twistedEigenspace 1 0 := by
    rw [← Fractional.phase_eq,pow_zero];exact fixed.mpr rfl
  have t := finite_iterate T.toTwisted h v x l k q (by simp) m a (by simp only [Nat.cast_one,mul_one];exact b) c
  simp only [Nat.cast_one,mul_one,div_one] at t
  exact t

theorem product_of_iterate (h : ∀ l n, T.act (V.smul u l v) n x ∈ S) (p q : ℤ) :
    T.act u p (T.act v q x) ∈ S := by
  obtain ⟨k,a⟩ := T.toTwisted.truncation u x
  obtain ⟨d,b⟩ := T.toTwisted.truncation v x
  obtain ⟨r,c⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  induction q using WellFounded.induction (measure fun i : ℤ => (d-i).toNat).wf generalizing p with
  | h q ih =>
    by_cases z : d ≤ q
    · rw [show T.act v q x = 0 from b q z,WeakModule.act_def,map_zero];exact S.zero_mem
    let m := (d-q).toNat + (r-(p-k)).toNat
    have t := triangular T u v x (p-k) k q m a
      (fun _ le => b _ (by unfold m at le;omega)) (fun _ le => c _ (by unfold m at le;omega))
    rw [sub_add_cancel] at t
    rw [t]
    exact S.sub_mem (S.sum_mem fun i _ => S.smul_mem _ (h _ _))
      (S.sum_mem fun i _ => S.smul_mem _ (ih (q+↑(i+1:ℕ))
        (show (d-(q+↑(i+1:ℕ))).toNat < (d-q).toNat by omega) _))

theorem iterate_of_product (h : ∀ p q, T.act u p (T.act v q x) ∈ S) (l n : ℤ) :
    T.act (V.smul u l v) n x ∈ S := by
  obtain ⟨k,a⟩ := T.toTwisted.truncation u x
  obtain ⟨d,b⟩ := T.toTwisted.truncation v x
  obtain ⟨r,c⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  induction l using WellFounded.induction (measure fun i : ℤ => (r-i).toNat).wf generalizing n with
  | h l ih =>
    by_cases z : r ≤ l
    · rw [c l z,WeakModule.act_def,map_zero];simp
    let q := n-k
    let m := (d-q).toNat + (r-l).toNat
    have t := triangular T u v x l k q m a
      (fun _ le => b _ (by unfold m at le;omega)) (fun _ le => c _ (by unfold m at le;omega))
    rw [Finset.sum_range_succ',add_comm _ (cbinom _ 0 • _)] at t
    have w := S.sub_mem (S.add_mem (h (l+k) q) (S.sum_mem
      (t:=Finset.range m) (fun i _ => S.smul_mem (coeff l (i+1)) (h (l+k-↑(i+1:ℕ)) (q+↑(i+1:ℕ))))))
      (S.sum_mem (t:=Finset.range m) (fun i _ => S.smul_mem (cbinom (k:ℂ) (i+1))
        (ih (l+↑(i+1:ℕ)) (show (r-(l+↑(i+1:ℕ))).toNat < (r-l).toNat by omega) (k+q-↑(i+1:ℕ)))))
    rw [t,sub_add_cancel,add_sub_cancel_right] at w
    simpa [cbinom,q] using w

#print axioms product_of_iterate
#print axioms iterate_of_product
end MonsterRoute.Products
