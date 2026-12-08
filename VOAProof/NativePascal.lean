import NativeJacobi
import VOA.Moonshine.LatticeTwistedScalar

/-! Both sides of the twisted Jacobi identity obey the same
Pascal recurrence, without assuming any relation between the fields.
Two boundary values suffice to propagate the whole identity. -/
noncomputable section
namespace MonsterRoute.Fractional.Native
open MonsterRoute.Fractional.Column (Trunc)
open VOA VOA.VertexOperatorAlgebra Module TwistedReduction
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ)
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (Z : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N)

def ordered (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) • Z u (l*n+k-i*n) (Y v (m+i*n) x)

def forward (u v : A) (x : M) (l k m : ℤ) :=
  ∑ᶠ i, ordered n Y Z u v x l k m i

def iterate (u v : A) (x : M) (l k m : ℤ) :=
  ∑ᶠ i, right n V Z u v x l k m i

variable {n} [NeZero n]

omit [NeZero n] in
theorem fsum {u v : A} {x : M} {m : ℤ} {d : ℕ}
    (cut : ∀ i : ℤ, d ≤ i → Y v (m+i*n) x = 0) (l k : ℤ) :
    forward n Y Z u v x l k m = ∑ i ∈ Finset.range (d+1), ordered n Y Z u v x l k m i := by
  classical
  unfold forward
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range (d+1)).image (fun i : ℕ => (i:ℤ))),
    Finset.sum_image (by exact Int.ofNat_injective.injOn)]
  intro i hi
  by_cases neg : i < 0
  · exact (hi (by simp [ordered,cbz_apply_neg _ neg])).elim
  refine Finset.mem_image.mpr ⟨i.toNat,Finset.mem_range.mpr ?_,by omega⟩
  by_contra! h
  exact hi (by simp [ordered,cut i (by omega)])

theorem forward_step (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    forward n Y Z u v x (l+1) k m =
      forward n Y Z u v x l (k+n) m - forward n Y Z u v x l k (m+n) := by
  obtain ⟨b,h⟩ := tr v x
  have pn := NeZero.pos n
  let d := (b-m).toNat
  have ge (i : ℤ) (hi : d ≤ i) : i ≤ i*n := le_mul_of_one_le_right (by omega) (by omega)
  have c : ∀ i : ℤ, d ≤ i → Y v (m+i*n) x = 0 := fun i hi => h _ (by have := ge i hi; unfold d at hi; omega)
  have t : ∀ i : ℤ, d ≤ i → Y v (m+n+i*n) x = 0 := fun i hi => h _ (by have := ge i hi; unfold d at hi; omega)
  rw [fsum (n := n) Y Z c,fsum (n := n) Y Z c,fsum (n := n) Y Z t]
  apply Column.Boundary.telescope
  · simp [ordered,show (l+1)*n+k = l*n+(k+n) by ring]
  · intro i
    unfold ordered
    rw [Nat.cast_add,Nat.cast_one,cbz_pascal_up,add_sub_cancel_right,negOnePow_succ,
      show (l+1)*n+k-((i:ℤ)+1)*n = l*n+k-i*n by ring,
      show l*n+(k+n)-((i:ℤ)+1)*n = l*n+k-i*n by ring,
      show m+((i:ℤ)+1)*n = m+n+i*n by ring]
    module
  · simp [ordered,t _ le_rfl]

omit [NeZero n] in
theorem isum {u v : A} {l : ℤ} {d : ℕ}
    (cut : ∀ i : ℕ, d ≤ i → V.smul u (l+i) v = 0) (x : M) (k m : ℤ) :
    iterate n V Z u v x l k m = ∑ i ∈ Finset.range (d+1), right n V Z u v x l k m i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra h
  exact hi (by simp [right,cut i (by simp at h; omega)])

theorem iterate_step (u v : A) (x : M) (l k m : ℤ) :
    iterate n V Z u v x (l+1) k m =
      iterate n V Z u v x l (k+n) m - iterate n V Z u v x l k (m+n) := by
  obtain ⟨b,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let d := (b-l).toNat
  have c : ∀ i : ℕ, d ≤ i → V.smul u (l+i) v = 0 := fun i hi => h _ (by unfold d at hi; omega)
  have t : ∀ i : ℕ, d ≤ i → V.smul u (l+1+i) v = 0 := fun i hi => h _ (by unfold d at hi; omega)
  rw [isum (n := n) V Z t,isum (n := n) V Z c,isum (n := n) V Z c]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have q := @Column.Boundary.telescope N _ (right n V Z u v x l (k+n) m) (right n V Z u v x l k (m+n))
    (fun i => -right n V Z u v x (l+1) k m i) d
  have e := q (by simp [right,cbinom,show k+n+m = k+(m+n) by ring])
    (fun i => by
      simp only [right,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,sub_neg_eq_add,
        show ((k:ℂ)+n)/n = k/n+1 by rw [add_div,div_self nn], cbinom_eq_ringChoose,Ring.choose_succ_succ,
        show k+n+m-((i:ℤ)+1)*n = k+m-i*n by ring,
        show k+(m+n)-((i:ℤ)+1)*n = k+m-i*n by ring,
        show l+((i:ℤ)+1) = l+1+i by ring,add_smul]
      abel) (by simp [right,t _ le_rfl])
  rw [Finset.sum_neg_distrib,sub_neg_eq_add] at e
  rw [e]
  abel

theorem ordered_fin (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    (Function.support (ordered n Y Z u v x l k m)).Finite := by
  obtain ⟨b,h⟩ := tr v x
  apply (Set.finite_Icc (0:ℤ) (b-m)).subset
  intro i hi
  by_contra out
  apply hi
  rcases lt_or_ge i 0 with neg|nn
  · simp [ordered,cbz_apply_neg _ neg]
  simp only [Set.mem_Icc] at out
  have pn := NeZero.pos n
  have ge : i ≤ i*n := le_mul_of_one_le_right nn (by omega)
  simp [ordered,h _ (by omega : b ≤ m+i*n)]

theorem left_eq (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    (∑ᶠ i, left n Y Z u v x l k m i) =
      forward n Y Z u v x l k m - negOnePow l • forward n Y Z v u x l m k := by
  let f : End ℂ N := negOnePow l • LinearMap.id
  have t := ordered_fin (n := n) Y Z tr v u x l m k
  have ft : (Function.support (fun i => f (ordered n Y Z v u x l m k i))).Finite :=
    t.subset (fun i h z => h (by simp [z]))
  change _ = (∑ᶠ i, ordered n Y Z u v x l k m i) - f (∑ᶠ i, ordered n Y Z v u x l m k i)
  rw [map_finsum f t,← _root_.finsum_sub_distrib (ordered_fin (n := n) Y Z tr u v x l k m) ft]
  congr 1
  funext i
  simp only [left,ordered,f,LinearMap.smul_apply,LinearMap.id_apply,smul_sub]
  module

variable (n) in
def defect (u v : A) (x : M) (l k m : ℤ) :=
  forward n Y Z u v x l k m - negOnePow l • forward n Y Z v u x l m k - iterate n V Z u v x l k m

theorem defect_step (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    defect n V Y Z u v x (l+1) k m =
      defect n V Y Z u v x l (k+n) m - defect n V Y Z u v x l k (m+n) := by
  unfold defect
  rw [forward_step (n := n) Y Z tr,forward_step (n := n) Y Z tr v,iterate_step,negOnePow_succ]
  module

theorem sides (tr : Trunc Y) (u v : A) (x : M) (K B k m : ℤ)
    (first : ∀ i ≥ k, (i-k)%n = 0 → ∀ j ≥ m, (j-m)%n = 0 → ∀ l, K ≤ i → defect n V Y Z u v x l i j = 0)
    (second : ∀ i ≥ k, (i-k)%n = 0 → ∀ j ≥ m, (j-m)%n = 0 → ∀ l, B ≤ j → defect n V Y Z u v x l i j = 0)
    (l : ℤ) : identity n V Y Z u v x l k m := by
  have pn := NeZero.pos n
  have step (a b : ℤ) (h : (a-b)%n = 0) : (a+n-b)%n = 0 := by
    rw [add_sub_right_comm,Int.add_emod,h,Int.emod_self]; simp
  have all : ∀ d : ℕ, ∀ i ≥ k, (i-k)%n = 0 → ∀ j ≥ m, (j-m)%n = 0 →
      K+B-i-j < d → ∀ a, defect n V Y Z u v x a i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi p j hj q h a
      by_cases b : K ≤ i
      · exact first i hi p j hj q a b
      exact second i hi p j hj q a (by omega)
    | succ d ih =>
      intro i hi p j hj q h a
      rw [show a = (a-1)+1 by ring,defect_step (n := n) V Y Z tr,
        ih (i+n) (by omega) (step i k p) j hj q (by omega),
        ih i hi p (j+n) (by omega) (step j m q) (by omega),sub_self]
  unfold identity
  rw [left_eq (n := n) Y Z tr]
  exact sub_eq_zero.mp (all ((K+B-k-m).toNat+1) k le_rfl (by simp) m le_rfl (by simp) (by omega) l)

#print axioms sides
end MonsterRoute.Fractional.Native
