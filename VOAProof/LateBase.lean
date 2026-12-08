import PartialExtension
import BaseOrder
import LateLinear

/-! Remove homogeneity by taking finite maxima. A phase of the column
automorphism may contain several phases of the generating symmetry. -/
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

open Residue
local notation "Good" => Late n W C.field (T.terminal j)

theorem base_homogeneous (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W)
    {d : ℕ} {a t c : ℤ} {y w : B} (ay : y ∈ W.grading a)
    (dy : y ∈ part (T.z^C.c) (Fractional.root n ^ d)) (tw : w ∈ W.grading t)
    (x : T.cell j T.baseIndex) (cu : T.output j x ∈ V.grading c) :
    Good d y w (T.put j T.baseIndex x) := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  let f := fun i : ℕ => avg T.z n (T.a⁻¹ ^ i) y
  have one (i : ℕ) (hi : i ∈ range n) : Good d (f i) w (T.put j T.baseIndex x) := by
    let r : Fin n := ⟨i,mem_range.mp hi⟩
    have rt : ((T.a^r.val)⁻¹)^n = 1 := by rw [inv_pow,T.root_eq,inv_one]
    have b : f i ∈ part T.z (T.a^r.val)⁻¹ := by
      unfold f
      rw [inv_pow]
      exact avg_mem T.period (inv_ne_zero (T.nz r)) rt _
    by_cases nz : f i = 0
    · rw [nz];exact Residue.zero_left
    have phase : ((Fractional.root n ^ j.val)⁻¹)^r.val = Fractional.root n ^ d := by
      apply smul_left_injective ℂ nz
      dsimp only
      rw [← C.align,inv_pow,pow_right_comm T.a,← inv_pow,← power b]
      unfold f
      rw [average_power,mem.mp dy,map_smul]
    exact ⟨(a+c)*(n:ℤ),fun k hk ok l m => base_order C forms sv sw r (avg_grade ay _ _ _) b tw x cu phase
      l k m ok hk⟩
  have sum (s : Finset ℕ) (sub : s ⊆ range n) : Good d (∑ i ∈ s, f i) w (T.put j T.baseIndex x) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];exact Residue.zero_left
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (one i (sub (mem_insert_self _ _))).left C.truncation
        (ih ((subset_insert _ _).trans sub))
  have h := sum (range n) (Subset.refl _)
  unfold f at h
  rwa [avg_total T.pos T.pr.inv] at h

theorem base_late (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W)
    {d : ℕ} {y : B} (dy : y ∈ (T.z^C.c).twistedEigenspace n d)
    (w : B) (x : T.cell j T.baseIndex) : Good d y w (T.put j T.baseIndex x) := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  refine T.by_cell T.baseIndex (fun z => Good d y w (T.put j T.baseIndex z)) ?_
    (fun _ _ p q => by rw [map_add];exact p.source C.truncation q) x
  intro h x hx
  by_cases zero : x = 0
  · rw [zero,map_zero];exact Residue.zero_source
  obtain ⟨c,eq⟩ : ∃ c : ℤ, (c:ℂ) = h := by
    by_contra no
    have a := T.output_weight x hx
    rw [adjWeight_eq_bot V (not_exists.mp no),Submodule.mem_bot] at a
    exact zero (T.output_injective j (a.trans (map_zero _).symm))
  subst h
  have cu := T.output_weight x hx
  rw [adjWeight_cast] at cu
  rw [← phase_eq] at dy
  have pr := Fractional.primitive T.pos
  have nz := pow_ne_zero d (pr.ne_zero T.pos.ne')
  have rt : (Fractional.root n ^ d)^n = 1 := by rw [pow_right_comm,pr.pow_eq_one,one_pow]
  let f := avg (T.z^C.c) n (Fractional.root n ^ d)
  rw [← avg_self T.pos nz dy]
  refine DoubleCover.by_grade W (fun b => Good d (f b) w (T.put j T.baseIndex x)) ?_
    (fun _ _ p q => by rw [map_add];exact p.left C.truncation q) y
  intro a b ab
  have ph : f b ∈ part (T.z^C.c) (Fractional.root n ^ d) :=
    avg_mem (by rw [pow_right_comm,T.period,one_pow]) nz rt _
  exact DoubleCover.by_grade W (fun u => Good d (f b) u (T.put j T.baseIndex x))
    (fun _ _ tw => base_homogeneous C forms sv sw (avg_grade ab _ _ _) ph tw x cu)
    (fun _ _ p q => p.right C.truncation q) w

#print axioms base_late
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
