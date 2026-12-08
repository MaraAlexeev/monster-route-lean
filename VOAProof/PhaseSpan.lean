import OddPair
import VOA.Moonshine.TrialityTheta
import ProductSpaces

/-! Acting on one nonzero cyclic eigenvector by all modes of a prescribed
phase spans the entire resulting phase in a simple theory. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

open VOA.Moonshine.SigmaExist Module
variable {V W} {g : Aut V} {n : ℕ} {a b : ℂ}

def part (g : Aut V) (a : ℂ) := Module.End.eigenspace g.toLinearEquiv.toLinearMap a

theorem mem {x} : x ∈ part g a ↔ g x = a • x := End.mem_eigenspace_iff
theorem fixed {x} : x ∈ part g 1 ↔ g x = x := by rw [mem,one_smul]

theorem multiply {x y} (h : x ∈ part g a) (k : y ∈ part g b) (i) :
    V.smul x i y ∈ part g (a*b) := by
  rw [mem,g.map_smul',mem.mp h,mem.mp k,V.smul_smul_left,V.smul_smul_right,smul_smul]

theorem power {x} (h : x ∈ part g a) (i : ℕ) : (g^i) x = a^i • x := by
  induction i with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ i ih => rw [pow_succ',Aut.mul_apply,ih,map_smul,mem.mp h,smul_smul,pow_succ]

def avg (g : Aut V) (n : ℕ) (a : ℂ) : A →ₗ[ℂ] A :=
  (n:ℂ)⁻¹ • ∑ i ∈ Finset.range n, (a^i)⁻¹ • (g^i).toLinearEquiv.toLinearMap

theorem avg_val (g : Aut V) (n : ℕ) (a : ℂ) (x) :
    avg g n a x = (n:ℂ)⁻¹ • ∑ i ∈ Finset.range n, (a^i)⁻¹ • (g^i) x := by
  simp [avg,LinearMap.sum_apply]

theorem avg_self (hn : 0 < n) (nz : a ≠ 0) {x} (h : x ∈ part g a) : avg g n a x = x := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [avg_val,power h,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ nz),one_smul,
    Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]

theorem avg_mem (per : g^n = 1) (nz : a ≠ 0) (root : a^n = 1) (x) :
    avg g n a x ∈ part g a := by
  let f := fun i : ℕ => (a^i)⁻¹ • (g^i) x
  have rot : (∑ i ∈ Finset.range n, f (i+1)) = ∑ i ∈ Finset.range n, f i := by
    have t := Finset.sum_range_succ' f n
    have e : f n = f 0 := by simp only [f,root,per,pow_zero]
    rw [Finset.sum_range_succ,e] at t
    exact (add_right_cancel t).symm
  rw [mem,avg_val,map_smul,smul_comm]
  congr 1
  change g (∑ i ∈ Finset.range n, f i) = a • ∑ i ∈ Finset.range n, f i
  rw [map_sum,← rot,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [f]
  rw [map_smul,pow_succ' g,Aut.mul_apply,smul_smul,pow_succ,mul_inv,← mul_assoc,mul_comm a,
    mul_assoc,mul_inv_cancel₀ nz,mul_one]

theorem phase_span (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (na : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1)
    {y} (hy : y ∈ part g b) (ne : y ≠ 0)
    (S : Submodule ℂ A) (h : ∀ x ∈ part g a, ∀ j, V.smul x j y ∈ S) : part g (a*b) ≤ S := by
  let U := modeSpan (adjointWeakModule V) {y}
  have top : U = ⊤ := by
    refine (simple.2 U (fun u v j hv => act_mem_modeSpan _ _ u j hv)).resolve_left ?_
    intro t
    have m : y ∈ U := subset_modeSpan _ _ rfl
    rw [t,Submodule.mem_bot] at m
    exact ne m
  have inc : U ≤ S.comap (avg g n (a*b)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,j,t,ht,rfl⟩
    obtain rfl : t = y := ht
    change avg g n (a*b) (V.smul u j t) ∈ S
    have eq : avg g n (a*b) (V.smul u j t) = V.smul (avg g n a u) j t := by
      rw [avg_val,avg_val,V.smul_smul_left,VOA.LatGen.smul_sum_left]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Aut.map_smul,power hy,V.smul_smul_right,V.smul_smul_left,smul_smul,mul_pow,mul_inv,
        mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nb),mul_one]
    rw [eq]
    exact h _ (avg_mem per na ra u) j
  intro x hx
  have m : avg g n (a*b) x ∈ S := inc (show x ∈ U by rw [top]; trivial)
  rwa [avg_self pos (mul_ne_zero na nb) hx] at m


theorem avg_other (hn : a^n = 1) (nz : a ≠ 0) (hb : b^n = 1) (ne : b ≠ a)
    {x} (hx : x ∈ part g b) : avg g n a x = 0 := by
  have d : a⁻¹*b ≠ 1 := by
    intro h
    exact ne (by calc
      b = a * (a⁻¹*b) := (mul_inv_cancel_left₀ nz b).symm
      _ = a := by rw [h,mul_one])
  have e (i : ℕ) : (a^i)⁻¹*b^i = (a⁻¹*b)^i := by rw [mul_pow,inv_pow]
  rw [avg_val]
  simp only [power hx,smul_smul,e,← Finset.sum_smul]
  rw [geom_sum_eq d,mul_pow,inv_pow,hn,hb,inv_one,mul_one,sub_self,zero_div,mul_zero,zero_smul]

theorem phases (hn : 0 < n) (pr : IsPrimitiveRoot a n) (per : g^n = 1)
    (S : Submodule ℂ A) (inc : ∀ i, part g (a^i) ≤ S) : S = ⊤ := by
  have nz := pr.ne_zero hn.ne'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply eq_top_iff.mpr
  intro x _
  have t := S.sum_mem (t := Finset.range n) (fun i _ =>
    inc i (avg_mem per (pow_ne_zero _ nz) (by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]) x))
  have eq : (∑ i ∈ Finset.range n, avg g n (a^i) x) = x := by
    simp only [avg_val,← Finset.smul_sum]
    rw [Finset.sum_comm,Finset.sum_eq_single 0]
    · simp [← Nat.cast_smul_eq_nsmul ℂ,nn,Aut.one_apply]
    · intro j hj ne
      have d := pr.pow_ne_one_of_pos_of_lt ne (Finset.mem_range.mp hj)
      have e : (a^j)⁻¹ ≠ 1 := inv_ne_one.mpr d
      have p (i : ℕ) : ((a^i)^j)⁻¹ = ((a^j)⁻¹)^i := by rw [inv_pow,← pow_mul,mul_comm,pow_mul]
      simp only [p,← Finset.sum_smul]
      rw [geom_sum_eq e,inv_pow,← pow_mul,mul_comm j n,pow_mul,pr.pow_eq_one,one_pow,inv_one,sub_self,zero_div,zero_smul]
    · simp [hn]
  rwa [eq] at t

#print axioms phase_span
#print axioms phases
end MonsterRoute.Products
