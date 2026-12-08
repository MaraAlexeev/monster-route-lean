import PairingMatch

/-! Matching the normalized highest lines intertwines every vertex mode.
The rank-one recursion is applied separately in each charge direction.
Jacobi then extends the result from generators to arbitrary states. -/
noncomputable section
namespace MonsterRoute.Canonical.Model
open VOA VOA.VertexOperatorAlgebra Module VOA.Moonshine Neighbour
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
variable (M : Model V) (N : Model W)

open VOA.Classification.COne.LatRec

theorem compare_vacuum : M.compareMap N V.vacuum = W.vacuum := by
  rw [← M.vacuum,M.compare_v,N.vacuum]

theorem compare_one (u : V.grading 1) : M.compareMap N u = (M.align N u).val := by
  have t := M.compare_current N u (-1) V.vacuum
  rwa [V.smul_vacuum_neg_one,M.compare_vacuum,W.smul_vacuum_neg_one] at t

theorem translation (x) :
    V.smul (M.v x) (-2) V.vacuum = (1:ℂ) • V.smul (M.h x) (-1) (M.v x) := by
  rw [one_smul]
  exact M.F.translate M.sr M.hol M.c (M.l.high x)

theorem compare_lines (x y) (i : ℤ) :
    M.compareMap N (V.smul (M.v x) i (M.v y)) = W.smul (N.v x) i (N.v y) := by
  have t : ∀ i : ℤ, M.compareMap N (V.smul (M.v x) i (M.v y)) =
      W.smul (N.v x) i (M.compareMap N (M.v y)) := by
    apply intertw_vac (M.compareMap N) (M.compare_inj N) (h := (M.h x).val) (h' := (N.h x).val)
      (a := 1) (μ := (leech.form x y : ℂ)) _ (M.translation x) (N.translation x)
      (M.l.eigen M.hol M.c M.iso x y) _ (-leech.form x y) (by simp)
    · rw [M.compare_v,v,v,M.l.product,N.l.product,map_smul,M.compare_v]
    · intro n _ z
      rw [M.compare_current,M.align_h]
    · rw [M.compare_v]
      exact N.l.eigen N.hol N.c N.iso x y
  simpa only [M.compare_v] using t i

theorem compare_line (x) (i : ℤ) (a : A) :
    M.compareMap N (V.smul (M.v x) i a) = W.smul (N.v x) i (M.compareMap N a) := by
  obtain ⟨b,p⟩ := M.total_left N a
  induction p generalizing i with
  | line y => rw [M.compare_v,M.compare_lines]
  | zero => simp only [V.smul_zero_right,map_zero,W.smul_zero_right]
  | add _ _ j k => rw [V.smul_add_right,map_add,j,k,map_add,W.smul_add_right]
  | scale t _ j => rw [V.smul_smul_right,map_smul,j,map_smul,W.smul_smul_right]
  | @raise u n _ a b _ ih =>
    have t := congrArg (M.compareMap N) ((M.l.high x).commute u n i a)
    rw [map_sub,M.compare_current,map_smul] at t
    change M.compareMap N (V.smul (M.v x) i _) = _
    rw [M.compare_current]
    have q := (N.l.high x).commute (M.align N u) n i (M.compareMap N a)
    rw [M.align_eval] at q
    rw [ih,ih] at t
    exact sub_right_inj.mp (t.trans q.symm)

theorem hom : IsVOAHom V W (M.compareMap N) := by
  refine ⟨M.compare_vacuum N,?_⟩
  suffices ∀ a, a ∈ homSub V W (M.compareMap N) from fun a => this a
  intro a
  obtain ⟨b,p⟩ := M.total_left N a
  induction p with
  | line x =>
    intro i y
    rw [M.compare_v,M.compare_line]
  | zero => exact Submodule.zero_mem _
  | add _ _ j k => exact Submodule.add_mem _ j k
  | scale t _ j => exact Submodule.smul_mem _ t j
  | raise u i _ _ j =>
    refine homSub_smul _ (M.compare_inj N) ?_ j i
    intro n y
    rw [M.compare_one,M.compare_current]

/-- Transport a dual pair of bases so that the two Sugawara sums
can be compared term by term. -/
def transported : Frame W where
  b := M.F.b.map (M.align N)
  d i := M.align N (M.F.d i)
  p := N.F.p
  pair := N.F.pair
  symm := N.F.symm
  separates := N.F.separates
  dual := by intro i j; rw [Basis.map_apply,M.align_pair,M.F.dual]
  comm := N.F.comm
  value := N.F.value
  unit := N.F.unit

theorem conformal : M.compareMap N V.conformalVector = W.conformalVector := by
  have h : M.compareMap N M.F.casimir = (M.transported N).casimir := by
    rw [Frame.casimir,Frame.casimir,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M.compare_current,M.compare_one]
    simp only [transported,Basis.map_apply]
  rw [M.F.sugawara M.sr M.hol M.c,map_smul,(M.transported N).sugawara N.sr N.hol N.c] at h
  exact (smul_right_injective B (by norm_num : (2:ℂ) ≠ 0)) h

def inclusion : Inclusion V W :=
  ⟨M.compareMap N,M.compare_inj N,M.hom N,M.conformal N⟩

include M N in
theorem unique : ∃ j : Inclusion V W, Function.Bijective j.f := by
  refine ⟨M.inclusion N,M.compare_inj N,fun y => ?_⟩
  obtain ⟨x,p⟩ := N.total_left M y
  exact ⟨x,(M.paired N x).unique p.flip⟩

#print axioms unique
end MonsterRoute.Canonical.Model
