import NativeAssoc
import EigenFrame

/-! One ordered association test per pair implies full twisted
Jacobi. The proof works with arbitrary truncated fields on a vector
space, without grading, simplicity, or any locality hypothesis. -/
noncomputable section
namespace MonsterRoute.Fractional.Native
open MonsterRoute.Fractional.Column (Trunc)
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {Y : A →ₗ[ℂ] ℤ → End ℂ M} {Z : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N}

omit [NeZero n] in
theorem vanish_ordered (u v : A) (x : M) (l k m : ℤ)
    (cut : ∀ r ≥ m, Y v r x = 0) : forward n Y Z u v x l k m = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  rcases lt_or_ge i 0 with neg|nn
  · simp [ordered,cbz_apply_neg _ neg]
  have ge : 0 ≤ i*(n:ℤ) := mul_nonneg nn (by omega)
  simp [ordered,cut _ (by omega : m ≤ m+i*n)]

theorem reverse_iterate (der : Deriv n V Z) (u v : A) (x : M) (l k m : ℤ) :
    iterate n V Z u v x l k m = -negOnePow l • iterate n V Z v u x l m k := by
  obtain ⟨a,ha⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero v u
  let d := (max a b-l).toNat
  have c : ∀ i : ℕ, d ≤ i → V.smul u (l+i) v = 0 := fun i hi => ha _ (by unfold d at hi;omega)
  have t : ∀ i : ℕ, d ≤ i → V.smul v (l+i) u = 0 := fun i hi => hb _ (by unfold d at hi;omega)
  rw [isum (n := n) V Z c,isum (n := n) V Z t]
  exact reverse_sum V Z der u v x l k m _ (fun _ hi => t _ (by omega))

variable (H : Assoc n g Y Z)
include H

omit H [NeZero n] in
theorem next_ok {i k a : ℤ} (p : (i-k)%n = 0) (h : (k+a)%n = 0) : (i+a)%n = 0 := by
  apply Int.emod_eq_zero_of_dvd
  convert dvd_add (Int.dvd_of_emod_eq_zero p) (Int.dvd_of_emod_eq_zero h) using 1
  ring

omit H in
theorem from_residues (per : g^n = 1) (cut : Column.Trunc Y)
    (support : ∀ a u, u ∈ g.twistedEigenspace n a → ∀ k : ℤ, (k+a)%n ≠ 0 → Y u k = 0)
    (outer : ∀ a u, u ∈ g.twistedEigenspace n a → ∀ k : ℤ, (k+a)%n ≠ 0 → Z u k = 0)
    (test : ∀ a b u v, u ∈ g.twistedEigenspace n a → v ∈ g.twistedEigenspace n b →
      ∀ x (l k m : ℤ), (k+a)%n = 0 → (m+b)%n = 0 → identity n V Y Z u v x l k m)
    {a u} (hu : u ∈ g.twistedEigenspace n a)
    (v : A) (x : M) (l k m : ℤ) (hk : (k+a)%n = 0) : identity n V Y Z u v x l k m := by
  have phase {b v} (hv : v ∈ g.twistedEigenspace n b) : identity n V Y Z u v x l k m := by
    by_cases hm : (m+b)%n = 0
    · exact test a b u v hu hv x l k m hk hm
    unfold identity
    rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_zero_of_forall_eq_zero]
    · intro i
      have e : V.smul u (l+i) v ∈ g.twistedEigenspace n (a+b) := by
        rw [← phase_eq,pow_add]
        rw [← phase_eq] at hu hv
        exact multiply hu hv _
      rw [right,outer _ _ e _ (by
        intro h
        apply hm
        apply Int.emod_eq_zero_of_dvd
        have t := dvd_add (dvd_sub (Int.dvd_of_emod_eq_zero h) (Int.dvd_of_emod_eq_zero hk))
          (dvd_mul_left (n:ℤ) (i:ℤ))
        convert t using 1
        push_cast
        ring)]
      simp
    · intro i
      have off (d : ℤ) : (m+d*n+b)%n ≠ 0 := by
        rw [add_right_comm,Int.add_mul_emod_self_right]
        exact hm
      rw [left,support _ _ hv (m+i*n) (off i),outer _ _ hv (l*n+m-i*n)
        (by rw [show l*(n:ℤ)+m-i*n = m+(l-i)*n by ring]; exact off _)]
      simp
  let v' (b : ℕ) := avg g n (root n ^ b) v
  have ph (b : ℕ) : v' b ∈ g.twistedEigenspace n b := by
    rw [← phase_eq]
    have pr := primitive (NeZero.pos n)
    exact avg_mem per (pow_ne_zero _ (pr.ne_zero (NeZero.ne n)))
      (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) v
  have eq : ∑ b ∈ Finset.range n, v' b = v := resolution (NeZero.pos n) v
  suffices ∀ s : Finset ℕ, identity n V Y Z u (∑ b ∈ s, v' b) x l k m by
    rw [← eq]
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [identity,left,right,PreVertexAlgebra.smul_zero_right]
  | @insert b s nb ih =>
    rw [Finset.sum_insert nb]
    exact add_second cut (phase (ph b)) ih

theorem full (per : g^n = 1) {a u} (hu : u ∈ g.twistedEigenspace n a)
    (v : A) (x : M) (l k m : ℤ) (hk : (k+a)%n = 0) : identity n V Y Z u v x l k m := by
  refine from_residues per H.cut H.support H.outer ?_ hu v x l k m hk
  intro a b u v hu hv x l k m hk hm
  obtain ⟨K,hK⟩ := large H hu v x
  obtain ⟨B,hB⟩ := large H hv u x
  obtain ⟨U,hU⟩ := H.cut u x
  obtain ⟨W,hW⟩ := H.cut v x
  refine sides (n := n) V Y Z H.cut u v x (max K U) (max B W) k m ?_ ?_ l
  · intro i _ p j _ _ r hi
    rw [defect,hK i (by omega) (next_ok p hk),vanish_ordered (n := n) v u _ _ _ i (fun t ht => hU _ (by omega)),
      smul_zero,sub_zero,sub_self]
  · intro i _ _ j _ p r hj
    rw [defect,hB j (by omega) (next_ok p hm),vanish_ordered (n := n) u v _ _ _ j (fun t ht => hW _ (by omega)),
      reverse_iterate (derivative H per) u v,neg_smul,zero_sub,sub_self]

#print axioms full
end MonsterRoute.Fractional.Native
