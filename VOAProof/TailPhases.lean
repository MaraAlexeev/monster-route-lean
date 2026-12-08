import TailIterate
import PrimitiveMatch

/-! For any family of functionals, the states with a common lower
mode cutoff after exponential convolution form a subspace. A live
phase with exponent a forces exponent k*a on its kth power. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1500000
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def space (S : Set (Dual ℂ A)) (a : ℂ) : Submodule ℂ A where
  carrier := {u | ∃ m, ∀ f ∈ S, bounded V f a m u}
  zero_mem' := ⟨0,fun f _ _ _ _ => by
    simp only [PreVertexAlgebra.smul_zero_left,map_zero]
    exact map_zero _⟩
  add_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,k⟩
    refine ⟨min m n,fun f t r l z => ?_⟩
    simp only [PreVertexAlgebra.smul_add_left,map_add]
    exact (plus a _ _).trans (by rw [h f t r (by omega),k f t r (by omega),add_zero])
  smul_mem' := by
    rintro c x ⟨m,h⟩
    refine ⟨m,fun f t r l z => ?_⟩
    simp only [PreVertexAlgebra.smul_smul_left,map_smul,smul_eq_mul]
    rw [scale,h f t r l,mul_zero]

variable {V} {S : Set (Dual ℂ A)} {g : Aut V} {n : ℕ} {a b w : ℂ}

theorem multiply {u v} (h : u ∈ space V S a) (k : v ∈ space V S b) (r) :
    V.smul u r v ∈ space V S (a+b) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨l,k⟩ := k
  obtain ⟨K,z⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  exact ⟨m+l-2*K,fun f t => product (h f t) (k f t) K (fun i hi => z i hi.le) r⟩

theorem propagate (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (na : a ≠ 0) (ra : a^n = 1) {y} (hy : y ∈ part g a) (ne : y ≠ 0)
    (first : part g a ≤ space V S w) (k : ℕ) (p : 0 < k) :
    part g (a^k) ≤ space V S (k*w) := by
  induction k,p using Nat.le_induction with
  | base => simpa using first
  | succ k _ ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact phase_span simple pos per (pow_ne_zero _ na) na
      (by rw [← pow_mul,mul_comm,pow_mul,ra,one_pow]) hy ne _
      (fun _ t => multiply (ih t) (first hy))

theorem impossible (nz : w ≠ 0) (h : V.vacuum ∈ space V S w) (f) (t : f ∈ S) (x : A) :
    f x = 0 := by
  obtain ⟨m,h⟩ := h
  let k := (-m).toNat
  have z := h f t (-(k:ℤ)-1) (by unfold k;omega) x
  have e (i : ℕ) : f (V.smul V.vacuum (-(k:ℤ)-1+i) x) = if i = k then f x else 0 := by
    rw [PreVertexAlgebra.smul_vacuum_left]
    split_ifs <;> first | rfl | exact map_zero _ | omega
  simp_rw [e] at z
  rw [single] at z
  exact (mul_eq_zero.mp z).resolve_left (div_ne_zero (pow_ne_zero _ nz)
    (by exact_mod_cast Nat.factorial_ne_zero k))

#print axioms propagate
end MonsterRoute.CyclicFinite
