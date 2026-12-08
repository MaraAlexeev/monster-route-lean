import ProbeOrder

/-! Exact criterion for realizing vertical returns on a nonnegative
half-grid. The order test never asks for a reversed product or for
an independent Jacobi identity. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module Boundary
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (P : Probes I M)
    (T : TwistedModule g 2 M)

theorem necessary_order : SingleOrder (observed P T) g := by
  have tr : Trunc (observed P T).field := by rw [observed_field];exact T.truncation
  intro j u hu v x
  obtain ⟨a,ha⟩ := T.truncation u x
  let K := a + (a+j)%2
  have p : (K+j)%2 = 0 := by unfold K;omega
  refine ⟨K,p,fun l m => (reads_order _ tr _ _ _ _ _ _).mp ?_⟩
  rw [observed_field]
  have e := T.jacobi j u hu v x l K m (by simpa using p)
  have h : identity V T.YM u v x l K m := by
    simpa only [identity,left,right,Nat.cast_ofNat] using e
  unfold identity at h
  rw [left_eq _ T.truncation,vanish_ordered v u _ _ _ K (fun t ht => ha _ (by unfold K at ht;omega)),
    smul_zero,sub_zero] at h
  exact h

def halfGrid : Prop := ∀ a, T.weight a ≠ ⊥ → ∃ k : ℕ, a = (k:ℂ)/2

def observed_test (grid : halfGrid T) : Test g (observed P T) where
  unit := by
    intro k x i
    change P.p i (T.YM V.vacuum k x) = _
    rw [T.vacuum_YM]
    norm_num only [Nat.cast_ofNat]
    split <;> simp
  cut := by
    intro u x
    obtain ⟨a,ha⟩ := T.truncation u x
    refine ⟨a,fun k hk i => ?_⟩
    change P.p i (T.YM u k x) = 0
    rw [ha _ hk,map_zero]
  support := by
    intro j u hu k p x i
    change P.p i (T.YM u k x) = 0
    rw [T.support _ _ hu k (by simpa using p),LinearMap.zero_apply,map_zero]
  order := necessary_order P T
  weight := T.weight
  internal := T.isInternal
  finite := T.finrank
  grid := grid
  energy := by
    intro a x hx i
    change P.p i (T.YM V.conformalVector 2 x) = _
    have e := T.L0_weight a x hx
    norm_num only [Nat.cast_ofNat] at e
    rw [e,map_smul,smul_eq_mul]

namespace Table
variable {P} (B : Table g P)

theorem criterion (per : g^2 = 1) (marks : B.marked_unit) :
    (∃ T : TwistedModule g 2 M, halfGrid T ∧ B.agrees T) ↔
      ∃ R : Responses P A, B.Evaluated R ∧ Nonempty (Test g R) := by
  constructor
  · rintro ⟨U,grid,h⟩
    exact ⟨observed P U,B.evaluated_observed U marks h,⟨observed_test P U grid⟩⟩
  rintro ⟨R,h,⟨c⟩⟩
  exact ⟨(c.laws per).twist,c.grid,B.realizes R h (c.laws per)⟩

#print axioms criterion
end Table
end MonsterRoute.Fractional.Column
