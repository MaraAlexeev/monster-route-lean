import TailOrders
import TailBinomial

/-! Exponents add under every mode product. Apply both exponential
convolutions to Borcherds, isolate the leading iterate, and descend
from the truncation index. A binomial of degree i costs i shifts,
exactly the displacement of the corresponding higher iterate. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1600000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

private theorem higher {f : Dual ℂ A} {a b : ℂ} {m : ℤ} {u : A}
    (h : bounded V f (a+b) m u) (x : A) (p q : ℤ) (d : ℕ) (s : p+q ≤ m) :
    E a (fun i => E b (fun j => cbz (p+i) d * f (V.smul u (p+i+(q+j)-d) x))) = 0 := by
  let F := fun i : ℕ => E b (fun j => f (V.smul u (p+i+(q+j)-d) x))
  have e : Ends F := by
    obtain ⟨N,v⟩ := V.toPreVertexAlgebra.smul_eventually_zero u x
    refine ⟨(N-p-q+d+1).toNat,fun i l => ?_⟩
    unfold F
    rw [show (fun j : ℕ => f (V.smul u (p+i+(q+j)-d) x)) = 0 from
      funext (fun j => by rw [v _ (by omega),map_zero];rfl),map_zero]
  simp_rw [scale b]
  apply vanish_binomial a p d F e
  intro l le
  have t := compose a b _ (mode_ends (V := V) f u x (p+q-d+l))
  rw [h _ (by omega)] at t
  refine Eq.trans (congrArg (E a) ?_) t
  funext i
  unfold F
  apply congrArg (E b)
  funext j
  rw [show p+(↑(i+l):ℤ)+(q+j)-d = p+q-d+l+↑(i+j) by omega]

private theorem finite_BR (f : Dual ℂ A) (u v x : A) (p q r : ℤ) (d : ℕ)
    (endAt : ∀ i, r+d < i → V.smul u i v = 0) :
    f (BR V u v x r p q) =
      ∑ l ∈ Finset.range (d+1), cbz p l * f (V.smul (V.smul u (r+l) v) (p+q-l) x) := by
  let s := (Finset.range (d+1)).image (fun i : ℕ => (i:ℤ))
  rw [BR,finsum_eq_sum_of_support_subset _ (s := s) (by
    intro i hi
    rw [Function.mem_support] at hi
    rcases lt_or_ge i 0 with neg|pos
    · exact (hi (by rw [cbz_apply_neg _ neg,zero_smul])).elim
    by_cases t : i ≤ d
    · exact Finset.mem_image.mpr ⟨i.toNat,Finset.mem_range.mpr (by omega),by omega⟩
    exact (hi (by rw [endAt _ (by omega),PreVertexAlgebra.smul_zero_left,smul_zero])).elim),
    map_sum,show s = (Finset.range (d+1)).image (fun i : ℕ => (i:ℤ)) from rfl,
    Finset.sum_image (Set.injOn_of_injective (Nat.cast_injective (R := ℤ)))]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

theorem product {f : Dual ℂ A} {a b : ℂ} {m n : ℤ} {u v : A}
    (h : bounded V f a m u) (k : bounded V f b n v)
    (K : ℤ) (endAt : ∀ i, K < i → V.smul u i v = 0) (r : ℤ) :
    bounded V f (a+b) (m+n-2*K) (V.smul u r v) := by
  by_cases l : r ≤ K
  · suffices ∀ d : ℕ, ∀ t : ℤ, t+d = K → bounded V f (a+b) (m+n-2*K) (V.smul u t v) from
      this (K-r).toNat r (by omega)
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t eq y le x
      let p := m-K
      let q := y-p
      have pq : p+q = y := by unfold q;ring
      have z := orders h k x t p q (by unfold p;omega) (by unfold q p;omega)
      let G := fun (l i j : ℕ) => cbz (p+i) l * f (V.smul (V.smul u (t+l) v) (p+i+(q+j)-l) x)
      have f1 (i : ℕ) : E b (fun j => f (BR V u v x t (p+i) (q+j))) =
          ∑ l ∈ Finset.range (d+1), E b (G l i) := by
        rw [← sum b _ (fun l => G l i)]
        exact congrArg (E b) (funext fun j => finite_BR f u v x _ _ _ d (eq.symm ▸ endAt))
      simp_rw [f1] at z
      rw [sum a _ (fun l i => E b (G l i)),Finset.sum_eq_single 0] at z
      · have w := compose a b _ (mode_ends (V := V) f (V.smul u t v) x y)
        rw [← w]
        refine Eq.trans ?_ z
        congr 1
        funext i
        congr 1
        funext j
        simp only [G,Nat.cast_zero,cbz_zero,add_zero,sub_zero,one_mul]
        rw [show y+↑(i+j) = p+i+(q+j) by omega]
      · intro l mem ne
        have := Finset.mem_range.mp mem
        exact higher (ih (d-l) (by omega) (t+l) (by omega)) x p q l (by omega)
      · simp
  rw [endAt _ (by omega)]
  intro t _ x
  simp only [PreVertexAlgebra.smul_zero_left,map_zero]
  exact map_zero _

#print axioms product
end MonsterRoute.CyclicFinite
