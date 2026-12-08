import ShiftIterate
import SectorExponentials

/-! Translate by an actual lattice vector sρ. On an oscillator this
only changes the zero mode. In the iterate formula the extra term
therefore comes from exactly one summand. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.Moonshine VOA.VertexOperatorAlgebra

def T (s : ℕ) := translate triple ((s:ℤ) • diagonal)

theorem osc_translate (s : ℕ) (a : triple.carrier) (k : ℤ) (x) :
    osc a k (T s x) = T s (osc a k x) +
      (if k = 0 then (s:ℂ)*F diagonal a else 0) • T s x := by
  let b := (s:ℤ) • diagonal
  let c := if k = 0 then (s:ℂ)*F diagonal a else 0
  suffices (osc a k).comp (T s).toLinearMap =
      (T s).toLinearMap.comp (osc a k) + c • (T s).toLinearMap from
    LinearMap.congr_fun this x
  refine LinearMap.ext_on_range (latStateGen_span triple) fun ⟨p,d⟩ => ?_
  let f := fun y => triple.latticeCocycle y b
  change osc a k (move triple b f (mkEα triple d p)) =
    move triple b f (osc a k (mkEα triple d p)) + c • move triple b f (mkEα triple d p)
  have mv (p d) : move triple b f (mkEα triple d p) = f d • mkEα triple (d+b) p :=
    move_state triple b f p d
  rw [mv,map_smul]
  by_cases e : k = 0
  · subst k
    have z (p d) : osc a 0 (mkEα triple d p) = (F a d : ℂ) • mkEα triple d p :=
      smul_hSt_zero_latStateGen triple (copies_even e8_even 3) (copies_pos e8_posDef 3) a p d
    simp only [z,map_smul,mv,c,ite_true,b,map_add,map_smul,smul_eq_mul,fsym a diagonal,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,smul_smul,← add_smul]
    congr 1
    ring
  rw [osc_state _ _ _ e,osc_state _ _ _ e,mv,show c = 0 from ite_eq_right e,zero_smul,add_zero]

def pull (s : ℕ) (q : ℤ) (u : FockSpace) (n : ℤ) (x : FockSpace) :=
  (T s).symm ((V).smul u (n-s*q) (T s x))

private theorem nz_row (s : ℕ) (q : ℤ) (u : FockSpace) (a : triple.carrier)
    (r : ℕ) (_pos : 0 < r) (n : ℤ) (x) (k : ℤ) (neg : k < 0) :
    row a (-(r:ℤ)) n x (pull s q u) k = 0 := by
  rw [row,cbz_apply_neg _ neg,mul_zero,zero_smul]

private theorem pull_row (s : ℕ) (q : ℤ) (u : FockSpace) (a : triple.carrier)
    (r : ℕ) (pos : 0 < r) (n : ℤ) (x) (k : ℤ) :
    row a (-(r:ℤ)) n x (pull s q u) k =
      (T s).symm (row a (-(r:ℤ)) (n-s*q) (T s x) (ordinary u) k) +
      if k = 0 then -((factor (30*s) r * F diagonal a) • pull s q u (n-r) x) else 0 := by
  rcases lt_or_ge k 0 with neg|nn
  · rw [nz_row _ _ _ _ _ pos _ _ _ neg,row,cbz_apply_neg _ neg,mul_zero,zero_smul,
      map_zero,ite_eq_right neg.ne,add_zero]
  apply (T s).injective
  have h (v) : T s (osc a (-(r:ℤ)-k) v) = osc a (-(r:ℤ)-k) (T s v) := by
    rw [osc_translate,ite_eq_right (by omega),zero_smul,add_zero]
  rw [row,row,map_smul,map_sub,h,map_smul,map_add,LinearEquiv.apply_symm_apply,
    show n-s*q+k = n+k-s*q by ring,show -(r:ℤ)+(n-s*q)-k = -(r:ℤ)+n-k-s*q by ring]
  simp only [pull,ordinary,LinearEquiv.apply_symm_apply]
  rw [osc_translate]
  by_cases e : k = 0
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,PreVertexAlgebra.smul_add_right,
      PreVertexAlgebra.smul_smul_right,map_neg,map_smul,LinearEquiv.apply_symm_apply,
      cbz_zero,negOnePow_neg',negOnePow_natCast,show negOnePow 0 = 1 by simp [negOnePow],
      one_mul,one_smul,smul_add,smul_smul,sub_zero,show -(r:ℤ)+n = n-r by ring]
    have t : factor (30*s) r * F diagonal a = -((-1:ℂ)^r * (s * (F diagonal a : ℂ))) := by
      unfold factor
      push_cast
      ring
    simp only [t,one_smul,sub_zero]
    have cancel (c : ℂ) (v : FockSpace) : -((-c) • v) = c • v := (congrArg Neg.neg (neg_smul c v)).trans (neg_neg _)
    rw [cancel]
    abel
  rw [ite_eq_right e,ite_eq_right e,map_zero,add_zero,zero_smul,add_zero]

theorem pull_creation (s : ℕ) (q : ℤ) (u : FockSpace) (a : triple.carrier)
    (r : ℕ) (pos : 0 < r) (n : ℤ) (x) :
    pull s q (osc a (-(r:ℤ)) u) n x =
      (∑ᶠ k, row a (-(r:ℤ)) n x (pull s q u) k) +
      (factor (30*s) r * F diagonal a) • pull s q u (n-r) x := by
  have fin := row_finite a (-(r:ℤ)) (n-s*q) (T s x) u
  conv_lhs => rw [pull,iterate_row,map_finsum _ fin]
  simp_rw [pull_row s q u a r pos n x]
  rw [finsum_add_distrib,finsum_eq_single _ (0:ℤ) (fun k ne => ite_eq_right ne),
    ite_eq_left rfl,add_assoc,neg_add_cancel,add_zero]
  · exact fin.subset fun k h e => h (by simp only [e,map_zero])
  · exact (Set.finite_singleton (0:ℤ)).subset fun k h => by
      by_contra ne
      exact h (ite_eq_right ne)

#print axioms pull_creation
end MonsterRoute.Neighbour.Li
