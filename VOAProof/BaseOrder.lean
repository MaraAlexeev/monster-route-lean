import OriginalArrow
import SimpleColumn
import MovingColumn

/-! The actual column, observed at its ordinary output and started
there, satisfies ordered association with both insertions moving.
Only the outer insertion needs a specified phase. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
open Fractional.Recovery
namespace ReturnGrid
variable {T : ReturnGrid e n} {j : Fin n} (C : T.Column j)

theorem read_phase (sv : V.IsSimple) (i : Fin n) {y : B}
    (by' : y ∈ part T.z (T.a^i.val)⁻¹) (m : ℤ) (x : T.space j) :
    T.terminal j (C.field y m x) = (T.rows i).Z.val ((m:ℂ)/n) y (x i).val := by
  conv_lhs => rw [← T.sum_put x,map_sum,map_sum]
  rw [sum_eq_single i]
  · rw [C.exact_returns sv]
    simp only [singles,LinearMap.comp_apply,avg_self T.pos (inv_ne_zero (T.nz i)) by']
  · intro k _ ne
    rw [C.exact_returns sv]
    have diff : (T.a^i.val)⁻¹ ≠ (T.a^k.val)⁻¹ := fun h =>
      ne (Fin.ext (T.pr.pow_inj k.isLt i.isLt (inv_injective h).symm))
    have rt (r : Fin n) : ((T.a^r.val)⁻¹)^n = 1 := by rw [inv_pow,T.root_eq,inv_one]
    rw [singles,LinearMap.comp_apply,avg_other (rt k) (inv_ne_zero (T.nz k)) (rt i) diff by',
      map_zero,LinearMap.zero_apply]
  · simp

theorem base_order (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W)
    (i : Fin n) {a t c : ℤ} {y w : B} (ay : y ∈ W.grading a)
    (by' : y ∈ part T.z (T.a^i.val)⁻¹) (tw : w ∈ W.grading t)
    (x : T.cell j T.baseIndex) (cu : T.output j x ∈ V.grading c)
    {d : ℕ} (phase : ((Fractional.root n ^ j.val)⁻¹)^i.val = Fractional.root n ^ d)
    (l K q : ℤ) (ok : (K+d)%n = 0) (high : (a+c)*(n:ℤ) ≤ K) :
    Residue.P n C.field (T.terminal j) y w (T.put j T.baseIndex x) l K q =
    Residue.I n W C.field (T.terminal j) y w (T.put j T.baseIndex x) l K q := by
  obtain ⟨H,axis,place⟩ := RowProducts.placed T.per (T.rows i).law T.period (T.nz i) (T.root_eq i) T.fx
  let v := avg T.z n (T.a^i.val) w
  have tv := avg_grade tw T.z n (T.a^i.val)
  have bv := avg_mem T.period (T.nz i) (T.root_eq i) w
  have same (q : ℤ) : C.arrow i T.baseIndex q w = C.arrow i T.baseIndex q v := by
    unfold Column.arrow Reader.charged
    simp only [LinearMap.comp_apply,pow_zero T.a,div_one,v,
      avg_self T.pos (T.nz i) bv]
  have eq := original_order C i axis place forms sv sw ay by' tv bv x cu phase l K q ok
    (by rwa [bound_integer])
  refine Eq.trans ?_ (eq.trans ?_)
  · refine Jet.congr fun r => ?_
    rw [read_phase C sv.simple i by',C.on_put,same,original_arrow C i axis place forms sv sw tv bv x cu]
    rfl
  refine Jet.congr fun r => ?_
  rw [C.exact_returns sv.simple]
  simp only [singles,LinearMap.comp_apply,pow_zero T.a,inv_one,
    average_right by',avg_self T.pos (T.nz i) bv]

#print axioms base_order
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
