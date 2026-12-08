import InteriorPairs

/-! At ordinary output the outer charge selects the intermediate
row. The inner charge is then determined by the source row. -/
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

namespace Column
open Residue

def DistinctPairs : Prop :=
  ∀ i k : Fin n, i ≠ T.baseIndex → k ≠ T.baseIndex → i ≠ k →
    ∀ d y, y ∈ (T.z^C.c).twistedEigenspace n d → y ∈ part T.z (T.a^i.val)⁻¹ →
    ∀ w ∈ part T.z (T.a^i.val/T.a^k.val), ∀ x : T.cell j k, ∃ K : ℤ, (K+d)%n = 0 ∧
      ∀ l q, Native.forward n C.field C.returning y w (T.put j k x) l K q =
        Native.iterate n W C.returning y w (T.put j k x) l K q

theorem select_inner (i k : Fin n) {y : B} (by' : y ∈ part T.z (T.a^i.val)⁻¹)
    (w : B) (m : ℤ) :
    avg T.z n (T.a^k.val)⁻¹ (W.smul y m w) =
      W.smul y m (avg T.z n (T.a^i.val/T.a^k.val) w) := by
  change _ = mode (W.Y y) m (avg T.z n (T.a^i.val/T.a^k.val) w)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [(T.z^l).map_smul',power by',W.smul_smul_left,map_smul,smul_smul,inv_pow,inv_inv,
    inv_pow,div_pow,inv_div,div_eq_mul_inv]
  rfl

theorem restrict_inner (sv : V.IsSimple) (i k : Fin n) {d : ℕ} {y : B}
    (by' : y ∈ part T.z (T.a^i.val)⁻¹) (w : B) (x : T.cell j k)
    (h : Late n W C.field (T.terminal j) d y (avg T.z n (T.a^i.val/T.a^k.val) w) (T.put j k x)) :
    Late n W C.field (T.terminal j) d y w (T.put j k x) := by
  let b := T.a^i.val/T.a^k.val
  have nz := div_ne_zero (T.nz i) (T.nz k)
  have rt : b^n = 1 := by unfold b;rw [div_pow,T.root_eq,T.root_eq,div_one]
  have bw := avg_mem T.period nz rt w
  have same (q : ℤ) : C.arrow i k q (avg T.z n b w) = C.arrow i k q w := by
    unfold arrow Reader.charged
    rw [LinearMap.comp_apply,avg_self T.pos nz bw]
    rfl
  obtain ⟨a,p⟩ := h
  refine ⟨a,fun K high ok l q => Eq.trans ?_ ((p K high ok l q).trans ?_)⟩
  · refine Jet.congr fun r => ?_
    rw [read_phase C sv i by',read_phase C sv i by',C.on_put,C.on_put,same]
  refine Jet.congr fun r => ?_
  rw [C.exact_returns sv,C.exact_returns sv]
  simp only [singles,LinearMap.comp_apply,select_inner i k by',avg_self T.pos nz bw]

theorem by_outer {d : ℕ} {y w : B} (dy : y ∈ (T.z^C.c).twistedEigenspace n d)
    (x : T.space j)
    (h : ∀ i : Fin n, ∀ u ∈ (T.z^C.c).twistedEigenspace n d, u ∈ part T.z (T.a^i.val)⁻¹ →
      Late n W C.field (T.terminal j) d u w x) :
    Late n W C.field (T.terminal j) d y w x := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  let f := fun i : ℕ => avg T.z n (T.a⁻¹ ^ i) y
  have one (i : ℕ) (hi : i ∈ range n) : Late n W C.field (T.terminal j) d (f i) w x := by
    let r : Fin n := ⟨i,mem_range.mp hi⟩
    refine h r _ ?_ ?_
    · rw [← phase_eq,mem] at dy ⊢
      unfold f
      rw [average_power,dy,map_smul]
    · unfold f
      rw [inv_pow]
      exact avg_mem T.period (inv_ne_zero (T.nz r)) (by rw [inv_pow,T.root_eq,inv_one]) _
  have sum (s : Finset ℕ) (sub : s ⊆ range n) :
      Late n W C.field (T.terminal j) d (∑ i ∈ s, f i) w x := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];exact Residue.zero_left
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (one i (sub (mem_insert_self _ _))).left C.truncation
        (ih ((subset_insert _ _).trans sub))
  have p := sum (range n) (Subset.refl _)
  unfold f at p
  rwa [avg_total T.pos T.pr.inv] at p

#print axioms restrict_inner
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
