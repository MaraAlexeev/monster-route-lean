import ShellMoments

/-! Every squared-length-eight vector splits into two perpendicular
shortest vectors in exactly 23 unordered ways. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
variable {L : Lat} (S : System L)
local notation "dot" => B (L := L)
local notation "sq" => Q (L := L)

include S in
theorem eight_exists : ∃ w : L.carrier, L.form w w = 8 := by
  have pos : 0 < Fintype.card S.I := by rw [S.card]; decide
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  have ex : ∃ j, L.form (S.v j) (S.v i) = 0 := by
    by_contra! no
    have t : (∑ _ : S.I, (1:ℚ)) ≤ S.M (S.v i) 2 := by
      apply Finset.sum_le_sum
      intro j _
      unfold B
      exact_mod_cast (show (1:ℤ) ≤ (L.form (S.v j) (S.v i))^2 by
        have a := no j
        rcases lt_or_gt_of_ne a with h|h <;> nlinarith)
    rw [(S.moments _).1,Q,B,S.norm,Finset.sum_const,Finset.card_univ,S.card] at t
    norm_num at t
  obtain ⟨j,z⟩ := ex
  exact ⟨S.v j + S.v i,by simp [S.norm,L.isSymm.eq (S.v i) (S.v j),z]⟩

abbrev Face (w : L.carrier) := {x : L.carrier // L.form x x = 4 ∧ L.form x w = 4}

variable {w : L.carrier}

include S in
theorem face_bound (hw : L.form w w = 8) {x} (hx : L.form x x = 4) :
    -4 ≤ L.form x w ∧ L.form x w ≤ 4 := by
  have a := S.geo.2.2.2.1 (x-w) (sub_ne_zero.mpr (fun e => by subst x; omega))
  have b := S.geo.2.2.2.1 (x+w) (fun e => by
    have z := eq_neg_of_add_eq_zero_left e
    simp [z,hw] at hx)

  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,L.isSymm.eq w x,hx,hw] at a b
  omega

def hits (w : L.carrier) := Finset.univ.filter fun i =>
  L.form (S.v i) w = 4 ∨ L.form (S.v i) w = -4

theorem hits_count (hw : L.form w w = 8) : (hits S w).card = 46 := by
  let P := fun i => L.form (S.v i) w = 4 ∨ L.form (S.v i) w = -4
  have e : (20160:ℚ) * (hits S w).card =
      S.M w 8 - 14 * S.M w 6 + 49 * S.M w 4 - 36 * S.M w 2 := by
    have cnt : ((hits S w).card : ℚ) = ∑ i, if P i then (1:ℚ) else 0 := by
      rw [← Finset.sum_filter]
      simp [hits,P]
    rw [cnt]
    simp only [System.M,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ⟨lo,hi⟩ := face_bound S hw (S.norm i)
    dsimp only [P,B]
    generalize L.form (S.v i) w = t at *
    interval_cases t <;> norm_num
  obtain ⟨a,b,c,d,_⟩ := S.moments w
  rw [a,b,c,d,Q,B,hw] at e
  have t : ((hits S w).card : ℚ) = 46 := by norm_num at e; linarith
  exact_mod_cast t

def oriented (i : ↥(hits S w)) : Face (L := L) w := by
  have t : L.form (S.v i.val) w = 4 ∨ L.form (S.v i.val) w = -4 :=
    (Finset.mem_filter.mp i.property).2
  exact if h : L.form (S.v i.val) w = 4 then ⟨S.v i.val,S.norm _,h⟩
    else ⟨-S.v i.val,by simp [S.norm],by simp [t.resolve_left h]⟩

theorem orientation (i : ↥(hits S w)) :
    (oriented S i).val = S.v i.val ∨ (oriented S i).val = -S.v i.val := by
  unfold oriented
  split <;> simp

theorem oriented_bij (w : L.carrier) : Function.Bijective (oriented S (w := w)) := by
  constructor
  · intro i j eq
    have t := congrArg Subtype.val eq
    apply Subtype.ext
    apply S.inj
    rcases orientation S i with a|a <;> rcases orientation S j with b|b <;> rw [a,b] at t
    · exact t
    · exact (S.apart _ _ t).elim
    · exact (S.apart _ _ t.symm).elim
    · exact neg_inj.mp t
  · intro x
    obtain ⟨i,hi⟩ := S.covers _ x.property.1
    have m : i ∈ hits S w := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have t := x.property.2
      rcases hi with e|e <;> rw [e] at t
      · exact Or.inl t
      · rw [map_neg,LinearMap.neg_apply] at t; omega
    let j : ↥(hits S w) := ⟨i,m⟩
    refine ⟨j,Subtype.ext ?_⟩
    have t := (oriented S j).property.2
    have u := x.property.2
    change x.val = S.v j.val ∨ x.val = -S.v j.val at hi
    rcases orientation S j with a|a <;> rcases hi with b|b <;> rw [a] at t <;> rw [b] at u
    · exact a.trans b.symm
    · rw [map_neg,LinearMap.neg_apply] at u; omega
    · rw [map_neg,LinearMap.neg_apply] at t; omega
    · exact a.trans b.symm

include S in
theorem face_count (hw : L.form w w = 8) : Nat.card (Face (L := L) w) = 46 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (oriented_bij S w)),Nat.card_eq_fintype_card,
    Fintype.card_coe,hits_count S hw]

#print axioms eight_exists
#print axioms face_count
end MonsterRoute.Canonical.Kissing
