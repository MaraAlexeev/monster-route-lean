import FusionRows

/-! Construct the adjacent operator from one live integral ordinary
intertwiner on each row. Only one pair of consecutive mode products
must commute on each input. No pairing is needed. -/
noncomputable section
namespace MonsterRoute.Seeds.Model
open VOA Module Fractional.Column Pairing
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {N : ℕ} [NeZero N] {D : Rows C N} {E : Old C W}
    (R : ∀ i, Model D E i)
    (Y : ∀ i, Space (R 1) (R i) (R (i+1)))
    {w : A} (f : E.Ground w)

def step (w : A) (i : ZMod N) (m : ℤ) :=
  value (R 1) (R i) (R (i+1)) ((R 1).q w) m (Y i)

def allSteps (w : A) (m : ℤ) := ∑ i, step R Y w i m

include f in
theorem primary_all (k m : ℤ) :
    ⁅C.L k,allSteps R Y w m⁆ = -(m:ℂ) • allSteps R Y w (k+m) := by
  unfold allSteps
  rw [LieRing.of_associative_ring_bracket,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => primary_ground _ _ _ f (Y i) k m

theorem on_row (w : A) (i : ZMod N) (x : A) (h : D.toBlocks.In i x) (m : ℤ) :
    allSteps R Y w m x = (R (i+1)).j ((Y i).val m ((R 1).q w) ((R i).q x)) := by
  rw [allSteps,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rfl
  · intro k _ ne
    change (R (k+1)).j ((Y k).val m ((R 1).q w) ((R k).q x)) = 0
    rw [(R k).off i ne x h,map_zero,map_zero]
  · simp

def Commutes (w : A) : Prop :=
  ∀ i (x : (R i).M.carrier),
    (Y (i+1)).val 1 ((R 1).q w) ((Y i).val (-1) ((R 1).q w) x) =
    (Y (i+1)).val (-1) ((R 1).q w) ((Y i).val 1 ((R 1).q w) x)

theorem square_all (sq : Commutes R Y w) :
    ⁅allSteps R Y w 1,allSteps R Y w (-1)⁆ = 0 := by
  apply LinearMap.ext
  intro x
  refine D.toBlocks.total_of_add x (fun y => ⁅allSteps R Y w 1,allSteps R Y w (-1)⁆ y = 0)
    (fun _ _ a b => by rw [map_add,a,b,add_zero]) (fun i => ?_)
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    on_row R Y w i _ (D.same _ _),on_row R Y w i _ (D.same _ _),
    on_row R Y w (i+1) _ ((R _).inside _),on_row R Y w (i+1) _ ((R _).inside _),
    (R _).left,(R _).left]
  push_cast
  rw [sq i,sub_self]

include f in
theorem live_all (first : D.toBlocks.In 1 w)
    (live : ∀ i, Y i ≠ 0)
    (int : ∀ i (n : ℂ), (¬∃ m : ℤ, n = m) → ∀ x y, (Y i).val n x y = 0)
    (i : ZMod N) : ∃ x, D.toBlocks.In i x ∧ allSteps R Y w 1 x ≠ 0 := by
  by_contra! no
  have z : step R Y w i 1 = 0 := by
    apply LinearMap.ext
    intro x
    have t := no _ ((R i).inside ((R i).q x))
    rw [on_row R Y w i _ ((R i).inside _),(R i).left] at t
    exact t
  have zero (m : ℤ) : step R Y w i m = 0 := by
    have t := C.recover (primary_ground _ _ _ f (Y i)) m
    change C.J (step R Y w i 1) m = step R Y w i m at t
    rw [← t,z,Stress.J,lie_zero,neg_zero]
  have ne : (R 1).q w ≠ 0 := fun e => f.live (by
    have t := (R 1).right w
    rw [first,e,map_zero] at t
    exact t.symm)
  apply live i
  apply whole _ _ _ _ ne
  intro n y
  by_cases hn : ∃ m : ℤ, n = m
  · obtain ⟨m,rfl⟩ := hn
    have t := LinearMap.congr_fun (zero m) ((R i).j y)
    change (R (i+1)).j ((Y i).val m ((R 1).q w) ((R i).q ((R i).j y))) = 0 at t
    rw [(R i).left] at t
    exact (R _).inj (t.trans (map_zero _).symm)
  exact int i n hn _ _

def adjacent (f : E.Ground w) (first : D.toBlocks.In 1 w)
    (old : ∀ a ∈ U, ∃ u, E.M.YM u = a)
    (live : ∀ i, Y i ≠ 0)
    (int : ∀ i (n : ℂ), (¬∃ m : ℤ, n = m) → ∀ x y, (Y i).val n x y = 0)
    (sq : Commutes R Y w) : Adjacent D where
  R := allSteps R Y w 1
  grade := C.recover (primary_all R Y f) _
  shift := by
    intro i x h
    rw [on_row R Y w i x h]
    exact (R _).inside _
  live := live_all R Y f first live int
  primary := by
    intro k m
    rw [C.recover (primary_all R Y f),C.recover (primary_all R Y f)]
    exact primary_all R Y f k m
  cross := by
    intro a h
    obtain ⟨u,rfl⟩ := old a h
    have t : C.moving (allSteps R Y w 1) =
        ∑ i, (piece _ _ _ f (Y i)).field := by
      apply FormalDist.ext
      intro m
      rw [Stress.moving,C.recover (primary_all R Y f)]
      let ev : FormalDist (End ℂ A) →+ End ℂ A :=
        ⟨⟨fun g => g m,rfl⟩,fun _ _ => rfl⟩
      exact (map_sum ev (fun i => (piece _ _ _ f (Y i)).field) Finset.univ).symm
    rw [t]
    exact Reconstruction.Local.sum_right _ _ _ (fun i _ => local_piece _ _ _ f (Y i) u)
  square := by
    rw [C.recover (primary_all R Y f)]
    exact square_all R Y sq

#print axioms adjacent
end MonsterRoute.Seeds.Model
