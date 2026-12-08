import KissingFace

/-! Construct 24 orthogonal norm-eight vectors in a single class
modulo twice the lattice, starting from any norm-eight vector. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
variable {L : Lat} (S : System L)

private theorem half {I : Type} (card : Nat.card I = 46) (f : I → I)
    (inv : Function.Involutive f) (free : ∀ x, f x ≠ x) :
    ∃ g : Fin 23 → I, Function.Injective g ∧ ∀ i j, g i ≠ f (g j) := by
  classical
  let := Nat.finite_of_card_ne_zero (by rw [card]; decide : Nat.card I ≠ 0)
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at card
  let e := Fintype.equivFin I
  let s := Finset.univ.filter (fun x => e x < e (f x))
  let t := Finset.univ.filter (fun x => ¬ e x < e (f x))
  have flip (x) : e (f x) < e (f (f x)) ↔ ¬ e x < e (f x) := by
    rw [inv x,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (e.injective.ne (free x))⟩
  have equal : t.card = s.card := Finset.card_bij' (fun x _ => f x) (fun x _ => f x)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(flip x).mpr (Finset.mem_filter.mp hx).2⟩)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (flip x).mp h (Finset.mem_filter.mp hx).2⟩)
    (fun x _ => inv x) (fun x _ => inv x)
  have total : s.card + t.card = 46 :=
    (Finset.card_filter_add_card_filter_not _).trans (Finset.card_univ.trans card)
  let g := (Fintype.equivFinOfCardEq (α := ↥s) (show Fintype.card ↥s = 23 by
    rw [Fintype.card_coe]; omega)).symm
  refine ⟨fun i => (g i).val,fun _ _ h => g.injective (Subtype.ext h),?_⟩
  intro i j h
  have a := (Finset.mem_filter.mp (g i).property).2
  change (g i).val = f (g j).val at h
  rw [h,flip] at a
  exact a (Finset.mem_filter.mp (g j).property).2

structure Axes (L : Lat) where
  e : Fin 24 → L.carrier
  gram : ∀ i j, L.form (e i) (e j) = if i = j then 8 else 0
  common : ∀ i, ∃ x, e i = e 0 - (2:ℤ) • x

variable {w : L.carrier}

private def mate (hw : L.form w w = 8) (x : Face (L := L) w) : Face (L := L) w :=
  ⟨w-x.val,by
    simp only [map_sub,LinearMap.sub_apply,L.isSymm.eq w x.val,x.property.1,x.property.2,hw]
    norm_num⟩

include S in
private theorem cross (hw : L.form w w = 8) (x y : Face (L := L) w)
    (ne : x ≠ y) (other : x ≠ mate hw y) : L.form x.val y.val = 2 := by
  have a := S.geo.2.2.2.1 (x.val-y.val) (sub_ne_zero.mpr (fun h => ne (Subtype.ext h)))
  have b := S.geo.2.2.2.1 (x.val-(w-y.val)) (sub_ne_zero.mpr (fun h => other (Subtype.ext h)))
  simp only [map_sub,LinearMap.sub_apply,L.isSymm.eq w x.val,L.isSymm.eq w y.val,
    L.isSymm.eq y.val x.val,x.property.1,x.property.2,y.property.1,y.property.2,hw] at a b
  omega

include S in
theorem axes_at (hw : L.form w w = 8) : ∃ a : Axes L, a.e 0 = w := by
  have inv : Function.Involutive (mate hw) := fun x => Subtype.ext (sub_sub_cancel _ _)
  have free (x : Face (L := L) w) : mate hw x ≠ x := by
    intro eq
    have h : w-x.val = x.val := congrArg Subtype.val eq
    have t := congrArg (L.form x.val) h
    rw [map_sub,x.property.1,x.property.2] at t
    norm_num at t
  obtain ⟨g,inj,apart⟩ := half (face_count S hw) (mate hw) inv free
  let e : Fin 24 → L.carrier := Fin.cons w (fun i : Fin 23 => w - (2:ℤ) • (g i).val)
  have first : e 0 = w := rfl
  have rest (i : Fin 23) : e i.succ = w - (2:ℤ) • (g i).val := by simp [e]
  have wx (i) : L.form w (g i).val = 4 := (L.isSymm.eq _ _).trans (g i).property.2
  have xw (i) : L.form (g i).val w = 4 := (g i).property.2
  refine ⟨⟨e,?_,?_⟩,first⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [first,hw]
    · simp [first,rest,hw,wx,Ne.symm (Fin.succ_ne_zero b)]
    · simp [first,rest,hw,xw]
    · by_cases h : a = b
      · subst b
        simp [rest,hw,wx,xw,(g a).property.1]
      · have t := cross S hw (g a) (g b) (inj.ne h) (apart a b)
        simp [rest,hw,wx,xw,t,h]
  · intro i
    exact Fin.cases (motive := fun j => ∃ x, e j = e 0 - (2:ℤ) • x)
      ⟨0,by simp⟩ (fun j => ⟨(g j).val,rest j⟩) i

theorem axes_exist (geo : Frame.Geometry L) : Nonempty (Axes L) := by
  obtain ⟨T⟩ := system_exists geo
  obtain ⟨_,hw⟩ := eight_exists T
  obtain ⟨a,_⟩ := axes_at T hw
  exact ⟨a⟩

#print axioms axes_at
#print axioms axes_exist
end MonsterRoute.Canonical.Kissing
