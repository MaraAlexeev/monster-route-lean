import FractionalIterate
import Mathlib.RingTheory.PowerSeries.Derivative

/-! A nonzero germ can be cleared to a polynomial by at most one
fractional power of 1+X modulo integers. Compare the logarithmic
derivatives at infinity without dividing by either polynomial. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA PowerSeries Finset
set_option maxHeartbeats 700000
local notation "R" => PowerSeries ℂ

def shift (a : ℂ) : R := PowerSeries.mk (cbinom a)
def D (f : R) := (1+X) * PowerSeries.derivative f

theorem readD (f : R) (i : ℕ) :
    coeff i (D f) = coeff (i+1) f * (i+1:ℂ) + coeff i f * i := by
  rw [D,add_mul,one_mul,map_add,coeff_derivative]
  cases i with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ]

theorem eigen (a : ℂ) : D (shift a) = C a * shift a := by
  ext n
  rw [readD,coeff_C_mul,shift,coeff_mk,coeff_mk,cbinom,cbinom,prod_range_succ,Nat.factorial_succ]
  have t : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have u : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring

theorem prodD (f g : R) : D (f*g) = D f * g + f * D g := by
  simp only [D,Derivation.leibniz,smul_eq_mul]
  ring

def stops (f : R) (n : ℕ) := ∀ i, n < i → coeff i f = 0

theorem last {f : R} (nz : f ≠ 0) (h : ∃ n, stops f n) :
    ∃ n, stops f n ∧ coeff n f ≠ 0 := by
  classical
  refine ⟨Nat.find h,Nat.find_spec h,fun z => ?_⟩
  have t := Nat.find_spec h
  by_cases e : Nat.find h = 0
  · apply nz
    ext i
    rw [map_zero]
    rcases (show Nat.find h ≤ i by omega).eq_or_lt with rfl|lt
    · exact z
    exact t i lt
  apply Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  intro i hi
  rcases (show Nat.find h ≤ i by omega).eq_or_lt with rfl|lt
  · exact z
  exact t i lt

theorem top_mul {f g : R} {m n : ℕ} (a : stops f m) (b : stops g n) :
    coeff (m+n) (f*g) = coeff m f * coeff n g := by
  rw [coeff_mul,sum_eq_single (m,n)]
  · rintro ⟨i,j⟩ h ne
    have e : i+j = m+n := mem_antidiagonal.mp h
    by_cases t : m < i
    · exact mul_eq_zero_of_left (a i t) _
    have l : n < j := by
      by_contra bad
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_right _ (b j l)
  · simp

theorem stopD {f : R} {m} (h : stops f m) : stops (D f) m := by
  intro i t
  rw [readD,h i t,h _ (by omega),zero_mul,zero_mul,add_zero]

theorem distinct {a b : ℂ} {f : R} (ne : f ≠ 0)
    (p : ∃ m, stops (shift a * f) m) (q : ∃ n, stops (shift b * f) n) :
    ∃ k : ℤ, a-b = k := by
  have nz (x : ℂ) : shift x * f ≠ 0 := by
    refine mul_ne_zero (fun t => ?_) ne
    have h := congrArg (coeff 0) t
    simp [shift,cbinom] at h
  obtain ⟨m,u,x⟩ := last (nz a) p
  obtain ⟨n,v,y⟩ := last (nz b) q
  have eq : D (shift a * f) * (shift b * f) - (shift a * f) * D (shift b * f) =
      C (a-b) * ((shift a * f) * (shift b * f)) := by
    rw [prodD,prodD,eigen,eigen,map_sub]
    ring
  have t := congrArg (coeff (m+n)) eq
  rw [map_sub,coeff_C_mul,top_mul (stopD u) v,top_mul u (stopD v),top_mul u v,
    readD,readD,u _ (Nat.lt_succ_self m),v _ (Nat.lt_succ_self n)] at t
  refine ⟨(m:ℤ)-n,?_⟩
  push_cast
  apply mul_right_cancel₀ (mul_ne_zero x y)
  linear_combination -t

#print axioms distinct
end MonsterRoute.Branches
end

/-! Fixed matrix elements see the fractional part of the mode index.
Jacobi gives a polynomial after one binomial factor clears the branch. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

def read (x : M) (f : M →ₗ[ℂ] ℂ) (u v : A) (p t : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => f (T.YM (V.smul u (p-n) v) ((t+n)*N) x)

theorem clears (pn : 0 < N) {j : ℕ} {u : A} (hu : u ∈ g.twistedEigenspace N j)
    (x : M) (f : M →ₗ[ℂ] ℂ) (v : A) (p t : ℤ) (cut : ∀ i > p, V.smul u i v = 0) :
    ∃ k : ℤ, (k+j)%(N:ℤ) = 0 ∧ ∃ m, stops (shift ((k:ℂ)/N) * read T x f u v p t) m := by
  obtain ⟨a,ha⟩ := T.truncation u x
  obtain ⟨b,hb⟩ := T.truncation v x
  let k := (max (a+j) 0)*N-j
  have hN : (1:ℤ) ≤ N := by omega
  have hk : (k+j)%(N:ℤ) = 0 := by simp [k]
  have ku : a ≤ k := by
    have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ max (a+j) 0 by omega)
    rw [mul_one] at h
    unfold k
    omega
  refine ⟨k,hk,(b+k-t).toNat+(-t).toNat,?_⟩
  intro n hn
  let q := (t+n)*N-k
  have vcut (i : ℕ) : T.YM v (q+i*N) x = 0 := by
    apply hb
    have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ t+(n:ℤ) by omega)
    have h' : 0 ≤ (i:ℤ)*N := by positivity
    rw [mul_one] at h
    unfold q
    omega
  have vv : T.YM v q x = 0 := by simpa using vcut 0
  have h := Fractional.finite_iterate T hu v x (p-n) k q hk n
    (fun l hl => ha l (ku.trans hl)) (fun i _ => vcut i) (fun i hi => cut _ (by omega))
  simp only [vv,vcut,map_zero,smul_zero,sum_const_zero,sub_zero] at h
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => coeff i (shift ((k:ℂ)/N)) * coeff l (read T x f u v p t))]
  have z := congrArg f h.symm
  rw [map_sum,map_zero] at z
  refine Eq.trans (sum_congr rfl ?_) z
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [shift,read,coeff_mk,coeff_mk,map_smul,smul_eq_mul,Nat.cast_sub le]
  rw [show p-((n:ℤ)-i) = p-n+i by ring,
    show (t+((n:ℤ)-i))*N = k+q-i*N by unfold q; ring]

#print axioms clears
end MonsterRoute.Branches
end

/-! Recover the action of the twisting power on any eigenphase detected
by a nonzero fixed matrix element. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Products
variable {P : Type} [AddCommGroup P] [Module ℂ P] {h : Aut V}
  (S : TwistedModule h N P)

theorem phase_equal (pn : 0 < N) {a b : ℕ} {k l : ℤ}
    (hk : (k+a)%(N:ℤ) = 0) (hl : (l+b)%(N:ℤ) = 0)
    (e : ∃ t : ℤ, (k:ℂ)/N-(l:ℂ)/N = t) :
    Fractional.root N ^ a = Fractional.root N ^ b := by
  obtain ⟨t,eq⟩ := e
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  rw [← sub_div,div_eq_iff nn] at eq
  have v : k-l = t*(N:ℤ) := by exact_mod_cast eq
  have d : (N:ℤ) ∣ (a:ℤ)-b := by
    obtain ⟨i,p⟩ := Int.dvd_of_emod_eq_zero hk
    obtain ⟨j,q⟩ := Int.dvd_of_emod_eq_zero hl
    exact ⟨i-j-t,by linear_combination p - q - v⟩
  have r := Fractional.primitive pn
  obtain ⟨u,w⟩ := d
  have z : Fractional.root N ^ ((a:ℤ)-b) = 1 := by
    rw [w,zpow_mul,zpow_natCast,r.pow_eq_one,one_zpow]
  rw [zpow_sub₀ (r.ne_zero pn.ne'),zpow_natCast,zpow_natCast] at z
  exact (div_eq_one_iff_eq (pow_ne_zero _ (r.ne_zero pn.ne'))).mp z

theorem read_ne (x : M) (f : M →ₗ[ℂ] ℂ) (u v : A) (m p : ℤ) (le : m ≤ p)
    (ne : f (T.YM (V.smul u m v) (-(N:ℤ)) x) ≠ 0) :
    read T x f u v p (m-p-1) ≠ 0 := by
  intro e
  have z := congrArg (coeff (p-m).toNat) e
  rw [read,coeff_mk,map_zero,Int.toNat_of_nonneg (by omega),
    show p-(p-m) = m by ring,show (m-p-1+(p-m))*N = -(N:ℤ) by ring] at z
  exact ne z

/-- Simplicity lets us close any nonzero eigenvector against an opposite
eigenvector so the resulting fixed product has a nonzero reading. -/
theorem probe {z : Aut V} (simple : V.IsSimple) (pn : 0 < N) (per : z^N = 1)
    (x : M) (f : M →ₗ[ℂ] ℂ) (nz : f x ≠ 0)
    {b : ℂ} (nb : b ≠ 0) (rb : b^N = 1) {v : A} (hv : v ∈ part z b) (nv : v ≠ 0) :
    ∃ u ∈ part z b⁻¹, (∀ l, z (V.smul u l v) = V.smul u l v) ∧
      ∃ m, f (T.YM (V.smul u m v) (-(N:ℤ)) x) ≠ 0 := by
  by_contra no
  let F : A →ₗ[ℂ] ℂ :=
    { toFun := fun w => f (T.YM w (-(N:ℤ)) x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have inc : part z (b⁻¹*b) ≤ F.ker := by
    refine phase_span simple pn per (inv_ne_zero nb) nb (by rw [inv_pow,rb,inv_one]) hv nv _ ?_
    intro u hu m
    apply LinearMap.mem_ker.mpr
    by_contra nonzero
    refine no ⟨u,hu,fun l => fixed.mp ?_,m,nonzero⟩
    simpa only [inv_mul_cancel₀ nb] using multiply hu hv l
  rw [inv_mul_cancel₀ nb] at inc
  have t : f (T.YM V.vacuum (-(N:ℤ)) x) = 0 :=
    LinearMap.mem_ker.mp (inc (fixed.mpr z.map_vacuum))
  exact nz (by simpa [T.vacuum_YM] using t)

/-- Agreement on the modes of every product of the two insertions
forces the same fractional phase if one reading is nonzero. -/
theorem compare (pn : 0 < N) {a b : ℕ} {u : A}
    (hu : u ∈ g.twistedEigenspace N a) (hv : u ∈ h.twistedEigenspace N b)
    (x : M) (y : P) (f : M →ₗ[ℂ] ℂ) (d : P →ₗ[ℂ] ℂ) (v : A)
    (eq : ∀ m i : ℤ, f (T.YM (V.smul u m v) (i*N) x) = d (S.YM (V.smul u m v) (i*N) y))
    (m : ℤ) (ne : f (T.YM (V.smul u m v) (-(N:ℤ)) x) ≠ 0) :
    Fractional.root N ^ a = Fractional.root N ^ b := by
  obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let p := max r m
  have cut : ∀ i > p, V.smul u i v = 0 := fun i hi => hr i (by unfold p at hi; omega)
  let t := m-p-1
  have nz := read_ne T x f u v m p (by unfold p; omega) ne
  have same : read T x f u v p t = read S y d u v p t := by
    ext i
    rw [read,read,coeff_mk,coeff_mk,eq]
  obtain ⟨k,hk,P₁⟩ := clears T pn hu x f v p t cut
  obtain ⟨l,hl,P₂⟩ := clears S pn hv y d v p t cut
  rw [← same] at P₂
  exact phase_equal pn hk hl (distinct nz P₁ P₂)

#print axioms compare
end MonsterRoute.Branches
end

/-! A single normalized matrix coefficient restricted to the common
fixed algebra remembers which power was used. Neither twist has to
be irreducible. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ}

open Products
variable {P : Type} [AddCommGroup P] [Module ℂ P] {i j : ℕ}
  (T : TwistedModule (g^i) N M) (S : TwistedModule (g^j) N P)

theorem detects (simple : V.IsSimple) (pn : 0 < N) (per : g^N = 1)
    (x : M) (y : P) (f : M →ₗ[ℂ] ℂ) (d : P →ₗ[ℂ] ℂ) (nz : f x ≠ 0)
    (eq : ∀ w, g w = w → ∀ m : ℤ, f (T.YM w (m*N) x) = d (S.YM w (m*N) y)) :
    g^i = g^j := by
  let B := LinearMap.ker ((g^i).toLinearEquiv.toLinearMap - (g^j).toLinearEquiv.toLinearMap)
  have pr := Fractional.primitive pn
  let _ : NeZero N := ⟨pn.ne'⟩
  have top : B = ⊤ := by
    apply phases pn pr per
    intro r v hv
    by_cases zero : v = 0
    · rw [zero]; exact B.zero_mem
    let b := Fractional.root N ^ r
    have nb : b ≠ 0 := pow_ne_zero _ (pr.ne_zero pn.ne')
    have rb : b^N = 1 := by
      unfold b
      rw [pow_right_comm,pr.pow_eq_one,one_pow]
    obtain ⟨s,_,hs⟩ := pr.eq_pow_of_pow_eq_one (show (b⁻¹)^N = 1 by rw [inv_pow,rb,inv_one])
    obtain ⟨u,hu,fix,m,nonzero⟩ := probe T simple pn per x f nz nb rb hv zero
    have ph (k : ℕ) : u ∈ (g^k).twistedEigenspace N (s*k) := by
      rw [← Fractional.phase_eq,Products.mem,power hu,pow_mul,hs]
    have t := compare T S pn (ph i) (ph j) x y f d v (fun l => eq _ (fix l)) m nonzero
    rw [pow_mul,pow_mul,hs,inv_pow,inv_pow] at t
    have same : b^i = b^j := inv_injective t
    change (g^i) v - (g^j) v = 0
    rw [power hv,power hv]
    exact sub_eq_zero.mpr (congrArg (fun a : ℂ => a • v) same)
  apply Aut.ext
  apply LinearEquiv.ext
  intro u
  exact sub_eq_zero.mp (show u ∈ B by rw [top]; trivial)

/-- Even agreement at one vector is impossible between different powers.
This applies in particular to a linear intertwiner on a fixed-algebra
submodule, extended linearly to the whole space. -/
theorem disjoint (simple : V.IsSimple) (pn : 0 < N) (per : g^N = 1)
    (ne : g^i ≠ g^j) (L : M →ₗ[ℂ] P) (x : M)
    (eq : ∀ w, g w = w → ∀ m : ℤ, L (T.YM w (m*N) x) = S.YM w (m*N) (L x)) :
    L x = 0 := by
  by_contra h
  obtain ⟨f,n⟩ := Module.Projective.exists_dual_eq_one ℂ h
  apply ne
  exact detects T S simple pn per x (L x) (f.comp L) f (by simp [n])
    (fun w hw m => by simp only [LinearMap.comp_apply,eq w hw m])

#print axioms detects
#print axioms disjoint
end MonsterRoute.Branches
end
