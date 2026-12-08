import UnitOrder
import PoleGroup
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! The assumed zero forces a modular unit with the same poles as a
power of T. The quotient extends across all cusps. Its first correction
would have to vanish, contrary to the sign calculation. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

theorem width_divides (N : ℕ) (δ : SL(2,ℤ)) :
    (N:ℤ) ∣ (δ 1 0)^2 * ((N/N.gcd (den δ):ℕ):ℤ) := by
  have a : ((N.gcd (den δ)):ℤ) ∣ δ 1 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have t := mul_dvd_mul_right (dvd_mul_of_dvd_left a (δ 1 0)) ((N/N.gcd (den δ):ℕ):ℤ)
  rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← sq] at t
  exact t

theorem comparison_bound {g : Aut VnatVOA} (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    [Fintype (poleGroup g move bad)] (δ : SL(2,ℤ)) :
    ∃ a : ℝ, ∃ c, Leading (fun z : ℍ => mckayThompsonFun g (δ • z)) a c ∧
      (massAt (orderOf g):ℝ)*a ≤ -signedOrder (poleGroup g move bad) (den δ) := by
  classical
  let N := orderOf g
  let E := poleGroup g move bad
  let w := N/N.gcd (den δ)
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  have pw : 0 < w := Nat.div_pos (Nat.le_of_dvd pn (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ pn)
  have wp : (0:ℝ) < w := by positivity
  have mp : (0:ℝ) ≤ (massAt N:ℝ)/w := by positivity
  have out := outside move bad
  rw [signed_value]
  by_cases zero : regular N (den δ) ∧ mark N (den δ) ∈ E
  · obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
    obtain ⟨c,l⟩ := zero_leading (zero_level g pn move bad) H.holomorphic δ w pw
      (width_divides _ _) (marked_zero move bad δ zero.1 zero.2)
    refine ⟨_,c,l,?_⟩
    rw [ite_eq_left zero,mul_neg,← div_eq_mul_inv]
    have no : ¬ (regular N (den δ) ∧ allPrimes N * mark N (den δ) ∈ E) :=
      fun h => disjoint_marks E out _ h.2 zero.2
    rw [ite_eq_right no,sub_zero]
  rw [ite_eq_right zero,zero_sub,neg_neg]
  obtain ⟨r,h⟩ := moon_rate g δ
  obtain ⟨c,l,_⟩ := h.term
  refine ⟨r,c,l,?_⟩
  rcases h.nonneg.eq_or_lt with e|pos
  · rw [← e,mul_zero]
    split
    · exact mp
    · exact le_rfl
  obtain ⟨cop,eq⟩ := absolute_pole move bad δ pos h
  have yes : regular N (den δ) ∧ allPrimes N * mark N (den δ) ∈ E :=
    ⟨regular_of_exact cop,δ,⟨r,pos,h⟩,rfl⟩
  rw [ite_eq_left yes]
  change (massAt N:ℝ)*r ≤ (massAt N:ℝ)/w
  apply (le_div_iff₀ wp).mpr
  rw [mul_assoc,mul_comm r,show (w:ℝ)*r = 1 from eq,mul_one]

theorem no_zero (g : Aut VnatVOA) (move : has_move g) : nonvanishing_cusp g := by
  classical
  by_contra bad
  let E := poleGroup g move bad
  let _ : Fintype E := Fintype.ofFinite E
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  have out := outside move bad
  obtain ⟨c,ne,U,hol,n,inv,term,jet⟩ := unit_exists E pn out
  apply ne
  apply first_obstruction g pn (zero_level g pn move bad) (massAt (orderOf g)) U _ hol n
  · intro δ
    obtain ⟨a,x,h,b⟩ := comparison_bound move bad δ
    obtain ⟨y,ny,t⟩ := term δ
    simp only [zpow_zero,div_one] at t
    exact ⟨a,_,x,y,h,t,ny,b⟩
  · have eq (z : ℍ) : damp (-signedOrder E 0) z = qPar z ^ massAt (orderOf g) := by
      rw [infinity_order E out,neg_neg,← damp_one,← damp_mul,mul_one]
    simpa only [eq] using jet
  · intro δ m z
    simpa only [zpow_zero,one_mul] using inv δ m z

#print axioms no_zero
end MonsterRoute.Modular

namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat Heat.Twining
set_option synthInstance.maxSize 4096

/-- The weight conclusion has no additional cusp or sector-product hypothesis. -/
theorem fricke_weight {g : Aut VnatVOA} (move : has_move g)
    (quiet : ¬ reads_current g (orderOf g)) (s : Sample g (orderOf g)) :
    s.w = 1 - 1/(orderOf g:ℂ) :=
  weight_from_cusp (ConwayNorton.M8.autVnat_isOfFinOrder g).orderOf_pos move quiet
    (MonsterRoute.Modular.no_zero g move) s

theorem full_of_products {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications)
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      ¬ reads_current g (orderOf g) → ∃ s : Sample g (orderOf g), products_available s) : Goal G :=
  full_of_nonvanishing iso l (fun g _ _ move _ => MonsterRoute.Modular.no_zero g move) fields

#print axioms fricke_weight
#print axioms full_of_products
#check full_of_products
end MonsterRoute.Canonical
end
