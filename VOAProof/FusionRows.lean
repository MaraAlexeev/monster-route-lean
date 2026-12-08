import OpenSquare
import VOA.Huang.FusionC2
import VOA.Huang.BuhlSpanningMain

/-! Put ordinary old-algebra intertwiners on the integral rows.
Evaluation on the current gives a primary field local against
every old field. Only integral coefficients are used. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.SkewIntertwiner Module Fractional.Column Pairing
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {N : ℕ} [NeZero N] {D : Rows C N} {E : Old C W}

structure Model (D : Rows C N) (E : Old C W) (i : ZMod N) where
  M : LWModule W
  ir : M.IsIrreducibleLW
  j : M.carrier →ₗ[ℂ] A
  q : A →ₗ[ℂ] M.carrier
  left : ∀ x, q (j x) = x
  right : ∀ x, j (q x) = D.p i x
  act : ∀ u k x, q (E.M.act u k x) = M.isMod.act u k (q x)
  put : ∀ u k x, j (M.isMod.act u k x) = E.M.act u k (j x)

namespace Model
variable {i l : ZMod N} (R : Model D E 1) (S : Model D E i) (Z : Model D E l)

theorem inside (x) : D.toBlocks.In i (S.j x) := (S.right _).symm.trans (congrArg S.j (S.left x))

theorem off (r) (ne : i ≠ r) (x) (h : D.toBlocks.In r x) : S.q x = 0 := by
  have t := D.other i r ne x
  rw [h,← S.right] at t
  exact (S.left _).symm.trans (by rw [t,map_zero])

abbrev Space := intertwiningSpace R.M.isMod S.M.isMod Z.M.isMod

theorem finite (fin : C2Cofinite W) : FiniteDimensional ℂ (Space R S Z) :=
  Huang.FusionC2.finiteDimensional_intertwiningSpace_of_C2
    (Huang.BuhlSpanning.moduleC2Cofinite_of_irreducibleLW fin R.M R.ir) S.ir Z.ir

def value (x : R.M.carrier) (m : ℤ) : Space R S Z →ₗ[ℂ] End ℂ A where
  toFun Y := Z.j.comp ((Y.val m x).comp S.q)
  map_add' := by intro a b; ext y; simp
  map_smul' := by intro a b; ext y; simp

theorem comm (Y : Space R S Z) (x : R.M.carrier) (u : B) (m n : ℤ) (N : ℕ)
    (high : ∀ j : ℕ, N ≤ j → R.M.isMod.act u j x = 0) :
    ⁅mode (E.M.YM u) m,value R S Z x n Y⁆ =
      ∑ j ∈ Finset.range N, gBinom m j • value R S Z (R.M.isMod.act u j x) (m+n-j) Y := by
  apply LinearMap.ext
  intro y
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply]
  change E.M.act u m (Z.j (Y.val n x (S.q y))) - Z.j (Y.val n x (S.q (E.M.act u m y))) = _
  rw [← Z.put,S.act,← map_sub,WeakModule.act_def,WeakModule.act_def,Y.property.commutator]
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range N).image (fun j : ℕ => (j:ℤ))) (by
    intro j h
    rw [Function.mem_support] at h
    rcases lt_or_ge j 0 with neg|pos
    · exact (h (by rw [cbz_apply_neg _ neg,zero_smul])).elim
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat,by omega⟩
    by_cases e : k < N
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr e,rfl⟩
    have z : mode (R.M.isMod.YM u) k x = 0 := high k (by omega)
    exact (h (by rw [z,map_zero,LinearMap.zero_apply,smul_zero])).elim),
    Finset.sum_image (Set.injOn_of_injective (Nat.cast_injective (R := ℤ))),map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cbz_apply_nonneg _ (by omega),Int.toNat_natCast,map_smul,LinearMap.smul_apply,
    show (m:ℂ)+n-↑(j:ℤ) = ((m+n-(j:ℤ):ℤ):ℂ) by push_cast;ring]
  rfl

theorem inj : Function.Injective S.j := Function.LeftInverse.injective S.left

theorem whole (Y : Space R S Z) {v : R.M.carrier} (ne : v ≠ 0)
    (kill : ∀ n y, Y.val n v y = 0) : Y = 0 := by
  let K : WeakModule.Submodule' R.M.isMod.toWeakModule :=
    { carrier :=
        { carrier := {x | ∀ n y, Y.val n x y = 0}
          zero_mem' := by intro n y;rw [map_zero,LinearMap.zero_apply]
          add_mem' := by
            intro x z h k n y
            rw [map_add,LinearMap.add_apply,h n y,k n y,add_zero]
          smul_mem' := by
            intro c x h n y
            rw [map_smul,LinearMap.smul_apply,h n y,smul_zero] }
      act_mem := by
        intro u l x h n y
        have e := Y.property.jacobi u x y l 0 n
        change ∀ p y, Y.val p x y = 0 at h
        rw [finsum_eq_zero_of_forall_eq_zero (fun i => by
          rw [h _ _,h _ _,map_zero,smul_zero,sub_zero,smul_zero]),
          finsum_eq_single _ (0:ℤ) (fun i b => by rw [cbz_zero_left,ite_eq_right b,zero_smul]),
          cbz_zero,one_smul,Int.cast_zero,zero_add,sub_zero,add_zero] at e
        exact e.symm }
  rcases R.ir.2 K with z|t
  · have h : v ∈ K.carrier := kill
    rw [z,Submodule.mem_bot] at h
    exact (ne h).elim
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact (show ∀ m z, Y.val m x z = 0 from show x ∈ K.carrier by rw [t];trivial) n y

variable {w : A}

theorem primary_ground (F : E.Ground w) (Y : Space R S Z) (k m : ℤ) :
    ⁅C.L k,value R S Z (R.q w) m Y⁆ =
      -(m:ℂ) • value R S Z (R.q w) (k+m) Y := by
  have high (j : ℕ) (l : 2 ≤ j) : R.M.isMod.act W.conformalVector j (R.q w) = 0 := by
    rw [← R.act,F.primary j l,map_zero]
  rw [Stress.L,E.w,comm _ _ _ _ _ _ _ _ 2 high,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,sub_zero,
    ← R.act _ 1,F.energy,gBinom_zero,one_smul,
    show gBinom (k+1) 1 = ((k+1:ℤ):ℂ) by simp [gBinom],
    show k+1+m-1 = k+m by ring]
  apply LinearMap.ext
  intro y
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  change Z.j (Y.val ((k+1+m:ℤ):ℂ) (R.M.isMod.Lm1 (R.q w)) (S.q y)) + _ = _
  rw [Y.property.L_neg_one,LinearMap.smul_apply,map_smul,
    show ((k+1+m:ℤ):ℂ)-1 = ((k+m:ℤ):ℂ) by push_cast;ring]
  let z := Z.j (Y.val ((k+m:ℤ):ℂ) (R.q w) (S.q y))
  change -((k+1+m:ℤ):ℂ) • z + ((k+1:ℤ):ℂ) • z = -(m:ℂ) • z
  rw [← add_smul,show -((k+1+m:ℤ):ℂ)+((k+1:ℤ):ℂ) = -(m:ℂ) by push_cast;ring]

def piece (F : E.Ground w) (Y : Space R S Z) : Pairing.Part C :=
  ⟨fun m => value R S Z (R.q w) m Y,primary_ground R S Z F Y⟩

theorem local_piece (F : E.Ground w) (Y : Space R S Z) (u : B) :
    Local (E.M.YM u) (piece R S Z F Y).field := by
  let x := R.q w
  obtain ⟨N,h⟩ := R.M.isMod.truncation u x
  let f := fun j : ℕ => jumpDist j
    (fun k => value R S Z (R.M.isMod.act u j x) (-k-2-j) Y)
  have e : bracketDist (E.M.YM u) (piece R S Z F Y).field = ∑ j ∈ Finset.range N.toNat, f j := by
    apply FormalDist₂.ext
    intro p q
    rw [fd2_finset_sum_apply]
    have t := comm R S Z Y x u (-p-1) (-q-1) N.toNat (fun j l => h _ (by omega))
    rw [mode_apply,show -(-p-1)-1 = p by ring] at t
    rw [bracketDist_apply]
    change ⁅E.M.YM u p,value R S Z x (-q-1) Y⁆ = _
    rw [t]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -p-1+(-q-1)-(j:ℤ) = -(p+q)-2-j by ring]
    rfl
  refine ⟨N.toNat,?_⟩
  rw [e,map_sum]
  exact Finset.sum_eq_zero fun j hj =>
    mulBySubPow_eq_zero_of_le (Finset.mem_range.mp hj) (mulBySubPow_jumpDist j _)

#print axioms finite
#print axioms local_piece
end Model

namespace Model
variable {D₆ : Rows C 6} {P : Pairing C} {i l : ZMod 6}
    (R : Model D₆ E 1) (S : Model D₆ E i) (Z : Model D₆ E l)

theorem primary (F : Six D₆ E P) (Y : Space R S Z) (k m : ℤ) :
    ⁅C.L k,value R S Z (R.q F.current) m Y⁆ =
      -(m:ℂ) • value R S Z (R.q F.current) (k+m) Y :=
  primary_ground R S Z F.ground Y k m

def part (F : Six D₆ E P) (Y : Space R S Z) : Pairing.Part C := piece R S Z F.ground Y

theorem local_old (F : Six D₆ E P) (Y : Space R S Z) (u : B) :
    Local (E.M.YM u) (part R S Z F Y).field := local_piece R S Z F.ground Y u

#print axioms local_old
end Model
end MonsterRoute.Seeds
