import RegularCartan
import Chamber

/-! Recover the three factors from nonorthogonality of roots. -/
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.CartanLattices Alcove
set_option maxHeartbeats 1000000
open VOA.LatGen VOA.AffineGeneral.LatticeLie VOA.Moonshine
set_option synthInstance.maxSize 4096

abbrev pd3 := copies_pos e8_posDef 3
abbrev ev3 := copies_even e8_even 3
abbrev Roots3 := Root triple pd3
def br (i : Fin 3) (x : E) (hx : B x x = 2) : Roots3 :=
  ⟨block i x,(mem_normEq triple pd3).mpr (block_norm i hx)⟩

theorem root_block (a : Roots3) : ∃ i x, ∃ h : B x x = 2, a = br i x h := by
  let x : Fin 3 → E := a.val
  have t : ∑ i, B (x i) (x i) = 2 := root_form a
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! z
    simp [z] at t
  have other (j) (ne : j ≠ i) : x j = 0 := by
    by_contra nz
    have q := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => B (x k) (x k)) (Finset.subset_univ {j,i})
      (fun k _ _ => nonneg_E8 _)
    rw [Finset.sum_pair ne,t] at q
    linarith [norm_two_le hi,norm_two_le nz]
  rw [Finset.sum_eq_single i (fun j _ ne => by simp [other j ne]) (by simp)] at t
  refine ⟨i,x i,t,Subtype.ext ?_⟩
  funext j
  change x j = if i = j then x i else 0
  split
  · next h => rw [h]
  · next h => exact other j (Ne.symm h)

theorem br_pair (i j x y hx hy) :
    triple.form (br i x hx).val (br j y hy).val = if i = j then B x y else 0 :=
  block_pair i j x y

theorem br_index {i j x y hx hy} (e : br i x hx = br j y hy) : i = j := by
  have t := br_pair i j x y hx hy
  by_contra ne
  rw [e,root_form,ite_eq_right ne] at t
  contradiction

theorem connected_E8 (k : Fin 8 → Fin 3)
    (h : ∀ i j, B (simple i) (simple j) ≠ 0 → k i = k j) (i) : k i = k 3 := by
  have edge (a b) (p : (∑ u, simple a u * ∑ v, CartanMatrix.E 8 u v * simple b v) ≠ 0) :=
    h a b (by rw [evalB]; exact p)
  have a := edge 0 2 (by decide)
  have b := edge 1 3 (by decide)
  have c := edge 2 3 (by decide)
  have d := edge 4 3 (by decide)
  have e := edge 5 4 (by decide)
  have f := edge 6 5 (by decide)
  have g := edge 7 6 (by decide)
  fin_cases i <;> simp_all

def Preserves (σ : Equiv.Perm Roots3) :=
  ∀ a b, triple.form (σ a).val (σ b).val = triple.form a.val b.val

def Sends (σ : Equiv.Perm Roots3) (i j : Fin 3) :=
  ∀ x hx, ∃ y hy, σ (br i x hx) = br j y hy

theorem sends_block {σ} (iso : Preserves σ) (i) : ∃ j, Sends σ i j := by
  choose k y hy eq using fun x hx => root_block (σ (br i x hx))
  have same (a ha b hb) (ne : B a b ≠ 0) : k a ha = k b hb := by
    have t := iso (br i a ha) (br i b hb)
    by_contra no
    rw [eq,eq,br_pair,br_pair,ite_eq_right no,ite_eq_left rfl] at t
    exact ne t.symm
  let l := fun j => k (simple j) (data_simple j).1
  refine ⟨l 3,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, B x (simple j) ≠ 0 := by
    by_contra! z
    have t : B x x = 0 := by
      conv_lhs => rhs; rw [← basis_sum x]
      simp only [map_sum,map_smul,z,smul_zero,Finset.sum_const_zero]
    omega
  have e : k x hx = l 3 := (same _ hx _ (data_simple j).1 hj).trans
    (connected_E8 l (fun _ _ => same _ _ _ _) j)
  exact ⟨_,hy x hx,by rw [eq,e]⟩

theorem block_perm {σ} (iso : Preserves σ) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i, Sends σ i (p i) := by
  choose k hk using sends_block iso
  have sur : Function.Surjective k := by
    intro j
    obtain ⟨a,ha⟩ := σ.surjective (br j (simple 0) (data_simple 0).1)
    obtain ⟨i,x,hx,rfl⟩ := root_block a
    obtain ⟨y,hy,e⟩ := hk i x hx
    exact ⟨i,br_index (e.symm.trans ha)⟩
  exact ⟨Equiv.ofBijective k (Finite.surjective_iff_bijective.mp sur),hk⟩

theorem sends_pow {σ : Equiv.Perm Roots3} {p : Equiv.Perm (Fin 3)}
    (h : ∀ i, Sends σ i (p i)) (n : ℕ) (i) : Sends (σ^n) i ((p^n) i) := by
  induction n with
  | zero => exact fun x hx => ⟨x,hx,rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy,e⟩ := ih x hx
    obtain ⟨z,hz,d⟩ := h _ y hy
    exact ⟨z,hz,by rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e,d]⟩

#print axioms block_perm
end MonsterRoute.Periodic
