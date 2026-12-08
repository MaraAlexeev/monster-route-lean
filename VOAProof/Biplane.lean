import Dodecad

/-! The eleven octads selected by the information positions give an
incidence design. Its transpose comes from the complementary dodecad. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open Code Finset
open scoped Matrix

structure Blocks (I J : Finset E) (r : E → Finset E) : Prop where
  sub : ∀ i ∈ I, r i ⊆ J
  size : ∀ i ∈ I, (r i).card = 5
  meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (r i ∩ r j).card = 2

structure Plane where
  I : Finset E
  J : Finset E
  r : E → Finset E
  c : E → Finset E
  rows : I.card = 11
  cols : J.card = 11
  R : Blocks I J r
  C : Blocks J I c
  inc : ∀ i ∈ I, ∀ j ∈ J, j ∈ r i ↔ i ∈ c j

namespace Side
variable {W : Bin} (s : Side W)

theorem inD {i} (hi : i ∈ s.A) : i ∈ s.D := (mem_erase.mp hi).2
theorem neA {i} (hi : i ∈ s.A) : i ≠ s.a := (mem_erase.mp hi).1
theorem neB {i} (hi : i ∈ s.A) : i ≠ s.b := fun e => s.other (e ▸ s.inD hi)
theorem apart {i j} (hi : i ∈ s.A) (hj : j ∈ s.opp.A) : i ≠ j :=
  fun e => (s.outside j).mp (s.opp.inD hj) (e ▸ s.inD hi)

def row (i : E) := (s.prescribe (fun j => if j=i then 1 else 0)).choose
theorem row_mem (i) : s.row i ∈ W := (s.prescribe _).choose_spec.1
theorem entry (i) {j} (hj : j ∈ s.A) : s.row i j = if j=i then 1 else 0 :=
  (s.prescribe _).choose_spec.2 j (mem_insert_of_mem hj)
theorem at_b {i} (hi : i ∈ s.A) : s.row i s.b = 0 :=
  ((s.prescribe _).choose_spec.2 s.b (mem_insert_self _ _)).trans (ite_eq_right (s.neB hi).symm)

theorem pair {i} (hi : i ∈ s.A) : support (s.row i) ∩ s.D = {s.a,i} := by
  have sub : support (s.row i) ∩ s.D ⊆ {s.a,i} := by
    intro j h
    obtain ⟨m,d⟩ := mem_inter.mp h
    by_cases e : j=s.a
    · exact mem_insert.mpr (.inl e)
    by_cases f : j=i
    · simp [f]
    exact False.elim (mem_support.mp m ((s.entry i (mem_erase.mpr ⟨e,d⟩)).trans (ite_eq_right f)))
  have nz : i ∈ support (s.row i) ∩ s.D :=
    mem_inter.mpr ⟨mem_support.mpr (by simp [s.entry i hi]),s.inD hi⟩
  have p := s.parity (s.row_mem i)
  have k := card_pos.mpr ⟨i,nz⟩
  apply eq_of_subset_of_card_le sub
  rw [card_pair (s.neA hi).symm]
  omega

theorem at_a {i} (hi : i ∈ s.A) : s.row i s.a = 1 :=
  bit_one (mem_support.mp (mem_inter.mp (show s.a ∈ support (s.row i) ∩ s.D by
    rw [s.pair hi]; simp)).1)

theorem other_six {x} (hx : x ∈ W) (b : x s.b = 0)
    (two : (support x ∩ s.D).card = 2) : (support x ∩ s.opp.A).card = 6 := by
  have e : support x ∩ s.opp.A = support x ∩ s.opp.D := by
    ext k
    simp only [mem_inter,A,mem_erase,mem_support]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun f => h.1 (f.symm ▸ b),h.2⟩⟩
  rw [e]
  have t := s.part x
  rw [two,s.six hx two] at t
  omega

def block (i) := s.opp.A \ support (s.row i)
theorem block_size {i} (hi : i ∈ s.A) : (s.block i).card = 5 := by
  have six := s.other_six (s.row_mem i) (s.at_b hi) (by rw [s.pair hi,card_pair (s.neA hi).symm])
  have e : s.block i = s.opp.A \ (support (s.row i) ∩ s.opp.A) := by
    ext k; simp only [block,mem_sdiff,mem_inter]; tauto
  rw [e,card_sdiff_of_subset inter_subset_right,six,card_A]

theorem blocks : Blocks s.A s.opp.A s.block where
  sub := fun _ _ => sdiff_subset
  size := fun _ => s.block_size
  meet := by
    intro i hi j hj n
    have e : support (s.row i + s.row j) ∩ s.D = {i,j} := by
      ext k
      by_cases d : k ∈ s.D
      · by_cases a : k = s.a
        · subst k
          simp [mem_support,s.at_a hi,s.at_a hj,bit_add,(s.neA hi).symm,(s.neA hj).symm]
        have m : k ∈ s.A := mem_erase.mpr ⟨a,d⟩
        simp only [mem_inter,mem_support,Pi.add_apply,s.entry _ m,mem_insert,mem_singleton]
        split_ifs <;> simp_all
      · have ni : k ≠ i := fun h => d (h.symm ▸ s.inD hi)
        have nj : k ≠ j := fun h => d (h.symm ▸ s.inD hj)
        simp only [mem_inter,d,mem_insert,mem_singleton,ni,nj]; tauto
    have q := s.other_six (W.add_mem (s.row_mem i) (s.row_mem j))
      (by simp [s.at_b hi,s.at_b hj]) (by rw [e,card_pair n])
    have f : support (s.row i + s.row j) ∩ s.opp.A =
        (s.block i ∪ s.block j) \ (s.block i ∩ s.block j) := by
      ext k
      simp only [block,mem_inter,mem_sdiff,mem_union,mem_support,Pi.add_apply]
      rcases bit (s.row i k) with h|h <;> rcases bit (s.row j k) with t|t <;>
        simp [h,t,bit_add]
    have sub : s.block i ∩ s.block j ⊆ s.block i ∪ s.block j :=
      inter_subset_left.trans subset_union_left
    rw [f,card_sdiff_of_subset sub] at q
    have t := card_union_add_card_inter (s.block i) (s.block j)
    rw [s.block_size hi,s.block_size hj] at t
    have v := card_le_card sub
    omega

theorem transpose {i j} (hi : i ∈ s.A) (hj : j ∈ s.opp.A) :
    s.row i j = s.opp.row j i := by
  have t := s.orth (s.row_mem i) (s.opp.row_mem j)
  have e : ∑ k ∈ ({i,j} : Finset E), s.row i k * s.opp.row j k =
      s.row i ⬝ᵥ s.opp.row j := by
    apply sum_subset (subset_univ _)
    intro k _ n
    simp only [mem_insert,mem_singleton,not_or] at n
    by_cases d : k ∈ s.D
    · by_cases a : k = s.a
      · subst k; rw [show s.a = s.opp.b from rfl,s.opp.at_b hj,mul_zero]
      rw [s.entry i (mem_erase.mpr ⟨a,d⟩),ite_eq_right n.1,zero_mul]
    · by_cases b : k = s.b
      · subst k; rw [s.at_b hi,zero_mul]
      rw [s.opp.entry j (mem_erase.mpr ⟨b,(s.outside k).mpr d⟩),ite_eq_right n.2,mul_zero]
  rw [← e,sum_pair (s.apart hi hj),s.entry i hi,s.opp.entry j hj,ite_eq_left rfl,ite_eq_left rfl,
    one_mul,mul_one] at t
  exact (show ∀ u v : Bit, u+v=0 → v=u by decide) _ _ t

def plane : Plane where
  I := s.A
  J := s.opp.A
  r := s.block
  c := s.opp.block
  rows := s.card_A
  cols := s.opp.card_A
  R := s.blocks
  C := by simpa only [opp_opp] using s.opp.blocks
  inc := by
    intro i hi j hj
    simp only [block,opp_opp,mem_sdiff,mem_support,s.transpose hi hj,hi,hj]

end Side
#print axioms Side.plane
end MonsterRoute.Canonical.Kissing
