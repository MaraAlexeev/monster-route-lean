import ComplementaryAxes

/-! Conversely, a primitive pairing forces transversality. Integrality
of ordinary weights propagates from any generators. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Channels SimpleScalars
universe v u
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {N : ℕ} [NeZero N] {A B : Phases C (ZMod N)}
    (a : A.Onto) (b : B.Onto) (R : Realization W C)

omit [NeZero N] in
theorem integral_add (i j k) (p : i+j=k) :
    Channels.phase (B.row b R k).h = Channels.phase (B.row b R i).h * Channels.phase (B.row b R j).h := by
  have t := congrArg (fun z => z * Channels.phase (B.row b R k).h) (Returns.old_integral b R i j k p)
  rw [← phase_add,sub_add_cancel,one_mul,phase_add] at t
  exact t.symm

theorem integral_all (h : Channels.phase (B.row b R 1).h = 1) (i : ZMod N) :
    ∃ d : ℤ, (B.row b R i).h = d := by
  apply (phase_integral _).mp
  have u : ∀ k : ℕ, Channels.phase (B.row b R k).h = 1 := by
    intro k
    induction k with
    | zero =>
      have t := integral_add b R 0 1 1 (zero_add _)
      rw [h,mul_one] at t
      rw [Nat.cast_zero,t]
    | succ k ih =>
      rw [Nat.cast_succ,integral_add b R _ _ _ rfl,ih,h,mul_one]
  simpa only [ZMod.natCast_zmod_val] using u i.val

variable [Abelian C] {S : SimpleScalars C}

include a b in
theorem transverse_of_pair (one : Simple (𝟙_ C)) {z : ℂ} (pr : IsPrimitiveRoot z N)
    (t : S.Pair (A.obj 1) (B.obj 1) z) : A.Transverse B := by
  rintro i j ⟨e⟩
  have u : S.Pair (A.obj i) (A.obj 1) 1 := pair_one.mpr (A.loop_self a _ _)
  have p := ((u.mul (t.symm.at_index b j)).map e).symm
  have h := p.unique ((pair_one.mpr loop_unit).symm) (A.invertible a _) one
  rw [one_mul] at h
  have q := pr.pow_inj j.val_lt (NeZero.pos N) (h.trans (pow_zero _).symm)
  rw [← ZMod.natCast_zmod_val j,q,Nat.cast_zero]

include b in
omit [NeZero N] in
theorem pair_add {z w : ℂ} {i j k : ZMod N} (p : i+j=k)
    (t : S.Pair (A.obj 1) (B.obj i) z) (u : S.Pair (A.obj 1) (B.obj j) w) :
    S.Pair (A.obj 1) (B.obj k) (z*w) := by
  let _ := B.strong b i j k p
  exact ((t.symm.mul u.symm).map (asIso (B.mul i j k p))).symm

#print axioms transverse_of_pair
#print axioms integral_all
end MonsterRoute.OppositeTensor.Phases
