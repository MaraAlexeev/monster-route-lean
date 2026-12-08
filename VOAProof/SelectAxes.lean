import PairedAxes
import PullAxis
import AxisWeights

/-! Select a cyclic subaxis by multiplying the label of any nonzero
old read. Multiplication by the CRT idempotent removes the unwanted
factor while preserving the observed pairing. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Channels SimpleScalars
universe v u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {N m k : ℕ} {A B : Phases C (ZMod N)} (b : B.Onto) (R : Realization W C)

theorem select (i : ZMod N) (d : N ∣ m*k) :
    ∃ f : ZMod m →+ ZMod N, f 1 = k • i := by
  let h : ℤ →+ ZMod N :=
    { toFun := fun z => (z:ZMod N) * (k • i)
      map_zero' := by simp
      map_add' := by intros;simp [add_mul] }
  have z : h m = 0 := by
    change (((m:ℕ):ℤ):ZMod N) * (k • i) = 0
    rw [Int.cast_natCast,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff ..).mpr d,zero_mul]
  exact ⟨ZMod.lift m ⟨h,z⟩,by rw [← Int.cast_one (R:=ZMod m),ZMod.lift_coe];simp [h]⟩

variable [Abelian C] {S : SimpleScalars C}

include b in
theorem scale_pair {i : ZMod N} {z : ℂ} (t : S.Pair (A.obj 1) (B.obj i) z)
    (k : ℕ) : S.Pair (A.obj 1) (B.obj (k • i)) (z^k) := by
  induction k with
  | zero =>
    rw [zero_smul,pow_zero]
    exact ((show S.Pair (𝟙_ C) (A.obj 1) 1 from pair_one.mpr loop_unit).map B.one).symm
  | succ k ih =>
    rw [succ_nsmul,pow_succ]
    exact pair_add b rfl ih t

include b in
theorem subaxis {i : ZMod N} {z : ℂ} (t : S.Pair (A.obj 1) (B.obj i) z)
    (d : N ∣ m*k) (fixed : z^k=z) :
    ∃ F : Phases C (ZMod m), ∃ f : F.Onto, S.Pair (A.obj 1) (F.obj 1) z ∧
      ((∀ i, Channels.phase (B.row b R i).h = 1) → (∀ i, Channels.phase (F.row f R i).h = 1)) := by
  obtain ⟨r,e⟩ := select i d
  refine ⟨B.pull r,B.pull_onto r b,?_,fun h j => h (r j)⟩
  change S.Pair (A.obj 1) (B.obj (r 1)) z
  rw [e]
  simpa only [fixed] using scale_pair b t k

omit [Abelian C] in
omit [Balanced C] in
theorem tensor_integral (s : Scalars R) {X Y : C} (x : HasInverse X) (y : HasInverse Y)
    (u : HasInverse (X ⊗ Y)) (central : loop X Y = 𝟙 _)
    (hx : Channels.phase (R.model X x).h = 1) (hy : Channels.phase (R.model Y y).h = 1) :
    Channels.phase (R.model (X ⊗ Y) u).h = 1 := by
  let I := R.read x y u (𝟙 _)
  have on_int : Channels.Arrow.On I 0 := by
    intro n ne
    apply s.support x y u _ (central.trans unit.symm)
    rw [map_one,← show Channels.phase 0=1 by simp [Channels.phase]]
    exact mt (phase_eq ..).mp ne
  have nz : I.val ≠ 0 := fun e => R.live x y u (𝟙 _) (by infer_instance) (Subtype.ext e)
  obtain ⟨k,t⟩ := common_coset I.property on_int nz
  have e : Channels.phase ((R.model X x).h + (R.model Y y).h - (R.model (X ⊗ Y) u).h) = 1 :=
    (phase_integral _).mpr ⟨-k,by rw [t];push_cast;ring⟩
  have h := congrArg (fun z => z * Channels.phase (R.model (X ⊗ Y) u).h) e
  rw [← phase_add,sub_add_cancel,phase_add,hx,hy,one_mul,one_mul] at h
  exact h.symm

#print axioms subaxis
#print axioms tensor_integral
end MonsterRoute.OppositeTensor.Phases
