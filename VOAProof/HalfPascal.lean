import HalfJacobi
import VOA.Moonshine.LatticeTwistedScalar

/-! Both sides of the half-twisted Jacobi identity obey the same
Pascal recurrence, without assuming any relation between the fields.
Two boundary values suffice to propagate the whole identity. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module TwistedReduction
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)

namespace Boundary
def ordered (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) • Y u (l*2+k-i*2) (Y v (m+i*2) x)

def forward (u v : A) (x : M) (l k m : ℤ) :=
  ∑ᶠ i, ordered Y u v x l k m i

def iterate (u v : A) (x : M) (l k m : ℤ) :=
  ∑ᶠ i, right V Y u v x l k m i

omit [Module ℂ M] in
theorem telescope {F G H : ℕ → M} {d : ℕ} (base : F 0 = G 0)
    (next : ∀ i, F (i+1) = G (i+1) - H i) (endpt : H d = 0) :
    ∑ i ∈ Finset.range (d+1), F i =
      (∑ i ∈ Finset.range (d+1), G i) - ∑ i ∈ Finset.range (d+1), H i := by
  rw [Finset.sum_range_succ H,endpt,add_zero,Finset.sum_range_succ' F,
    Finset.sum_range_succ' G,base]
  simp_rw [next,Finset.sum_sub_distrib]
  abel

theorem fsum {u v : A} {x : M} {m : ℤ} {d : ℕ}
    (cut : ∀ i : ℤ, d ≤ i → Y v (m+i*2) x = 0) (l k : ℤ) :
    forward Y u v x l k m = ∑ i ∈ Finset.range (d+1), ordered Y u v x l k m i := by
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
    forward Y u v x (l+1) k m =
      forward Y u v x l (k+2) m - forward Y u v x l k (m+2) := by
  obtain ⟨b,h⟩ := tr v x
  let d := (b-m).toNat
  have c : ∀ i : ℤ, d ≤ i → Y v (m+i*2) x = 0 := fun i hi => h _ (by unfold d at hi; omega)
  have t : ∀ i : ℤ, d ≤ i → Y v (m+2+i*2) x = 0 := fun i hi => h _ (by unfold d at hi; omega)
  rw [fsum Y c,fsum Y c,fsum Y t]
  apply telescope
  · simp [ordered,show (l+1)*2+k = l*2+(k+2) by ring]
  · intro i
    unfold ordered
    rw [Nat.cast_add,Nat.cast_one,cbz_pascal_up,add_sub_cancel_right,negOnePow_succ,
      show (l+1)*2+k-((i:ℤ)+1)*2 = l*2+k-i*2 by ring,
      show l*2+(k+2)-((i:ℤ)+1)*2 = l*2+k-i*2 by ring,
      show m+((i:ℤ)+1)*2 = m+2+i*2 by ring]
    module
  · simp [ordered,t _ le_rfl]

theorem isum {u v : A} {l : ℤ} {d : ℕ}
    (cut : ∀ i : ℕ, d ≤ i → V.smul u (l+i) v = 0) (x : M) (k m : ℤ) :
    iterate V Y u v x l k m = ∑ i ∈ Finset.range (d+1), right V Y u v x l k m i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra h
  exact hi (by simp [right,cut i (by simp at h; omega)])

theorem iterate_step (u v : A) (x : M) (l k m : ℤ) :
    iterate V Y u v x (l+1) k m =
      iterate V Y u v x l (k+2) m - iterate V Y u v x l k (m+2) := by
  obtain ⟨b,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let d := (b-l).toNat
  have c : ∀ i : ℕ, d ≤ i → V.smul u (l+i) v = 0 := fun i hi => h _ (by unfold d at hi; omega)
  have t : ∀ i : ℕ, d ≤ i → V.smul u (l+1+i) v = 0 := fun i hi => h _ (by unfold d at hi; omega)
  rw [isum V Y t,isum V Y c,isum V Y c]
  have q := @telescope M _ (right V Y u v x l (k+2) m) (right V Y u v x l k (m+2))
    (fun i => -right V Y u v x (l+1) k m i) d
  have e := q (by simp [right,cbinom,show k+2+m = k+(m+2) by ring])
    (fun i => by
      simp only [right,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_ofNat,sub_neg_eq_add,
        show ((k:ℂ)+2)/2 = k/2+1 by ring, cbinom_eq_ringChoose,Ring.choose_succ_succ,
        show k+2+m-((i:ℤ)+1)*2 = k+m-i*2 by ring,
        show k+(m+2)-((i:ℤ)+1)*2 = k+m-i*2 by ring,
        show l+((i:ℤ)+1) = l+1+i by ring,add_smul]
      abel) (by simp [right,t _ le_rfl])
  rw [Finset.sum_neg_distrib,sub_neg_eq_add] at e
  rw [e]
  abel

theorem ordered_fin (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    (Function.support (ordered Y u v x l k m)).Finite := by
  obtain ⟨b,h⟩ := tr v x
  apply (Set.finite_Icc (0:ℤ) (b-m)).subset
  intro i hi
  by_contra out
  apply hi
  rcases lt_or_ge i 0 with neg|nn
  · simp [ordered,cbz_apply_neg _ neg]
  simp only [Set.mem_Icc] at out
  simp [ordered,h _ (by omega : b ≤ m+i*2)]

theorem left_eq (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    (∑ᶠ i, left Y u v x l k m i) =
      forward Y u v x l k m - negOnePow l • forward Y v u x l m k := by
  let f : End ℂ M := negOnePow l • LinearMap.id
  have t := ordered_fin Y tr v u x l m k
  have ft : (Function.support (fun i => f (ordered Y v u x l m k i))).Finite :=
    t.subset (fun i h z => h (by simp [z]))
  change _ = (∑ᶠ i, ordered Y u v x l k m i) - f (∑ᶠ i, ordered Y v u x l m k i)
  rw [map_finsum f t,← _root_.finsum_sub_distrib (ordered_fin Y tr u v x l k m) ft]
  congr 1
  funext i
  simp only [left,ordered,f,LinearMap.smul_apply,LinearMap.id_apply,smul_sub]
  module

def defect (u v : A) (x : M) (l k m : ℤ) :=
  forward Y u v x l k m - negOnePow l • forward Y v u x l m k - iterate V Y u v x l k m

theorem defect_step (tr : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    defect V Y u v x (l+1) k m =
      defect V Y u v x l (k+2) m - defect V Y u v x l k (m+2) := by
  unfold defect
  rw [forward_step Y tr,forward_step Y tr v,iterate_step,negOnePow_succ]
  module

theorem sides (tr : Trunc Y) (u v : A) (x : M) (K B k m : ℤ)
    (first : ∀ i ≥ k, (i-k)%2 = 0 → ∀ j ≥ m, (j-m)%2 = 0 → ∀ l, K ≤ i → defect V Y u v x l i j = 0)
    (second : ∀ i ≥ k, (i-k)%2 = 0 → ∀ j ≥ m, (j-m)%2 = 0 → ∀ l, B ≤ j → defect V Y u v x l i j = 0)
    (l : ℤ) : identity V Y u v x l k m := by
  have all : ∀ d : ℕ, ∀ i ≥ k, (i-k)%2 = 0 → ∀ j ≥ m, (j-m)%2 = 0 →
      K+B-i-j < d → ∀ a, defect V Y u v x a i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi p j hj q h a
      by_cases b : K ≤ i
      · exact first i hi p j hj q a b
      exact second i hi p j hj q a (by omega)
    | succ d ih =>
      intro i hi p j hj q h a
      rw [show a = (a-1)+1 by ring,defect_step V Y tr,
        ih (i+2) (by omega) (by omega) j hj q (by omega),
        ih i hi p (j+2) (by omega) (by omega) (by omega),sub_self]
  unfold identity
  rw [left_eq Y tr]
  exact sub_eq_zero.mp (all ((K+B-k-m).toNat+1) k le_rfl (by omega) m le_rfl (by omega) (by omega) l)

#print axioms sides
end Boundary
end MonsterRoute.Fractional.Column
