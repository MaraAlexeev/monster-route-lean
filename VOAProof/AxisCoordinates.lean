import KissingAxes

/-! Integral coordinates in the orthogonal frame. The dot product is
eight times the lattice pairing. All coordinates have the same parity. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open Module
variable {L : Lat}

private theorem orthogonal_independent {I : Type} (v : I → L.carrier)
    (nonzero : ∀ i, L.form (v i) (v i) ≠ 0)
    (orth : ∀ i j, i ≠ j → L.form (v i) (v j) = 0) : LinearIndependent ℤ v := by
  rw [linearIndependent_iff']
  intro s f e i hi
  have t := congrArg (L.form (v i)) e
  rw [map_sum,Finset.sum_eq_single_of_mem i hi (by
    intro j _ ne
    rw [map_smul,orth i j ne.symm,smul_zero]),map_zero,map_smul,smul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_right (nonzero i)

namespace Axes
variable (a : Axes L) (geo : Frame.Geometry L)

def coord : L.carrier →ₗ[ℤ] (E → ℤ) := LinearMap.pi fun i => L.form (a.e i)

include geo in
theorem detect (x : L.carrier) (zero : ∀ i, a.coord x i = 0) : x = 0 := by
  by_contra ne
  let v : Option E → L.carrier := fun i => i.elim x a.e
  have li := orthogonal_independent (L := L) v (by
    rintro (_|i)
    · exact (geo.2.2.1 _ ne).ne'
    · change L.form (a.e i) (a.e i) ≠ 0
      rw [a.gram,ite_eq_left rfl]; decide) (by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact (L.isSymm.eq x (a.e j)).trans (zero j)
    · exact zero i
    · exact (a.gram i j).trans (ite_eq_right (fun e => h (congrArg some e))))
  have t := li.fintype_card_le_finrank
  rw [geo.1,Fintype.card_option,Fintype.card_fin] at t
  omega

include geo in
theorem injective : Function.Injective a.coord := by
  apply (injective_iff_map_eq_zero _).mpr
  exact fun x h => a.detect geo x (fun i => congrFun h i)

include geo in
theorem expansion (x : L.carrier) : ∑ i, a.coord x i • a.e i = (8:ℤ) • x := by
  apply a.injective geo
  funext j
  change L.form (a.e j) _ = L.form (a.e j) _
  rw [map_sum,map_smul]
  simp only [map_smul,a.gram,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  exact mul_comm _ _

include geo in
theorem dot (x y : L.carrier) :
    ∑ i, a.coord x i * a.coord y i = 8 * L.form x y := by
  have t := congrArg (L.form y) (a.expansion geo x)
  rw [map_sum,map_smul,smul_eq_mul,L.isSymm.eq y x] at t
  simp only [map_smul,smul_eq_mul,L.isSymm.eq y (a.e _)] at t
  exact t

theorem parity (x : L.carrier) (i : E) : a.coord x i ≡ a.coord x 0 [ZMOD 2] := by
  obtain ⟨v,h⟩ := a.common i
  change L.form (a.e i) x ≡ L.form (a.e 0) x [ZMOD 2]
  rw [h,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Int.modEq_iff_dvd.mpr ⟨L.form v x,by ring⟩

theorem pair_step (i j : E) : ∃ x : L.carrier, (2:ℤ) • x = a.e i - a.e j := by
  obtain ⟨v,h⟩ := a.common i
  obtain ⟨w,k⟩ := a.common j
  exact ⟨w-v,by rw [h,k,smul_sub]; abel⟩

theorem pair_coord (i j : E) :
    ∃ x, ∀ k, a.coord x k = (if k = i then 4 else 0) - (if k = j then 4 else 0) := by
  obtain ⟨x,h⟩ := a.pair_step i j
  refine ⟨x,fun k => ?_⟩
  have t := congrArg (L.form (a.e k)) h
  rw [map_smul,smul_eq_mul,map_sub,a.gram,a.gram] at t
  change L.form (a.e k) x = _
  split_ifs at * <;> omega

#print axioms expansion
#print axioms dot
#print axioms parity
end Axes
end MonsterRoute.Canonical.Kissing
