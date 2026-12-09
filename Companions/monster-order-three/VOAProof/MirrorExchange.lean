import MirrorCrossing
import MirrorProjective
import VOA.Modules.ZeroModeMult

/-! For the state algebra, the same analytic comparison already gives
projective locality. The exponent is fixed by truncation of the pair
of acting states and is independent of the third state or functional. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Crossing
open VOA Module Channels
set_option maxHeartbeats 800000
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem expansion (f : FormalDist₂ A) (N : ℕ) (p q : ℤ) :
    mulBySubPow N f p q =
      ∑ᶠ i : ℤ, (negOnePow i * cbz (N:ℤ) i) • f (p-N+i) (q-i) := by
  let g (i : ℕ) := (negOnePow i * cbz (N:ℤ) i) • f (p-N+i) (q-i)
  have a : (∑ᶠ i : ℕ, g i) =
      ∑ᶠ i : ℤ, (negOnePow i * cbz (N:ℤ) i) • f (p-N+i) (q-i) :=
    FieldCombinatorics.finsum_nat_to_int _ _ (fun i n => by rw [cbz_apply_neg _ n,mul_zero,zero_smul])
      (fun _ => rfl)
  rw [FieldCombinatorics.mulBySubPow_apply_sum,← a,
    TwistedReduction.finsum_nat_eq_sum_range (N+1) g (fun i hi => by
      unfold g
      rw [cbz_lt (by positivity) (by omega),mul_zero,zero_smul]),
    ← Finset.sum_range_reflect g (N+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have k : i ≤ N := by simpa using hi
  have t : N-i ≤ N := Nat.sub_le _ _
  unfold g
  rw [show N+1-1-i = N-i by omega,negOnePow_natCast,cbz_natCast_eq_choose t,
    Nat.choose_symm k,show p-(N:ℤ)+((N-i:ℕ):ℤ) = p-i by omega,← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

variable (Y : A →ₗ[ℂ] FormalDist (End ℂ A))

def modes : A →ₗ[ℂ] ℤ → End ℂ A where
  toFun u k := mode (Y u) k
  map_add' := by intro u v;funext k;rw [map_add];rfl
  map_smul' := by intro c u;funext k;rw [map_smul];rfl

def order (u v x : A) : FormalDist₂ A := fun p q => Y u p (Y v q x)

theorem ordered (u v x : A) (N : ℕ) (p q : ℤ) :
    mulBySubPow N (order Y u v x) p q =
      ∑ᶠ i, direct (modes Y) 1 u v x N (-p-1) (-q-1) i := by
  rw [expansion]
  refine finsum_congr fun i => ?_
  change _ • Y u _ (Y v _ _) =
    _ • Y u (-((N:ℤ)*↑(1:ℕ)+(-p-1)-i*↑(1:ℕ))-1) (Y v (-((-q-1)+i*↑(1:ℕ))-1) x)
  ring_nf

theorem defect_order (u v x : A) (c : ℂ) (N : ℕ) (p q : ℤ) :
    mulBySubPow N (Gluing.defect Y c u v x) p q =
      mulBySubPow N (order Y u v x) p q -
        ((-1:ℂ)^N * c) • mulBySubPow N (order Y v u x) q p := by
  induction N generalizing p q with
  | zero => rw [pow_zero,one_mul];rfl
  | succ N ih =>
    simp only [mulBySubPow_succ,LinearMap.comp_apply,mulBySub_apply,ih,pow_succ]
    module

theorem local_at (cut : Truncated (modes Y)) {u v x : A} {a b c : ℂ} (live : a ≠ 0)
    (phase : a*c=b) (h : Duality (modes Y) (modes Y) u v x a b)
    (N : ℕ) (tr : ∀ i : ℤ, N ≤ i → modes Y u i v = 0) :
    mulBySubPow N (Gluing.defect Y c u v x) = 0 := by
  funext p q
  have z := identity _ _ _ _ _ _ _ (cut u v) cut h N (-p-1) (-q-1)
  have r : (∑ᶠ i, rear (modes Y) (modes Y) u v x N (-p-1) (-q-1) i) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    unfold rear
    rcases lt_or_ge i 0 with neg|pos
    · rw [cbz_apply_neg _ neg,zero_smul]
    simp [tr _ (by omega : (N:ℤ) ≤ N+i)]
  rw [split_front _ _ _ _ _ _ cut,r,negOnePow_natCast,← phase] at z
  change mulBySubPow N _ p q = (0:A)
  rw [defect_order,ordered,ordered]
  apply smul_right_injective A live
  dsimp only
  rw [smul_zero]
  convert z using 1
  module

/-- Substitute this for the braided field condition in Gluing.Fields.
The Jacobi calculation is also definitionally the one needed in
Integral.CosetFields.jac, with the two scalars shown there. -/
theorem braided {G : Type} [AddCommGroup G] [Fintype G]
    (P : Gluing.Cocycle G Gluing.Phase) (proj : G → End ℂ A) (cut : Truncated (modes Y))
    {i j u v} (h : ∀ k x, proj k x = x →
      Duality (modes Y) (modes Y) u v x
        (Gluing.scalar (-P.F i j k)) (Gluing.scalar (-P.O i j - P.F j i k))) :
    ∃ N : ℕ, ∀ k x, proj k x = x →
      mulBySubPow N (Gluing.defect Y (Gluing.scalar (Gluing.exchange P i j k)) u v x) = 0 := by
  obtain ⟨m,t⟩ := cut u v
  refine ⟨m.toNat,fun k x e => local_at Y cut (Gluing.scalar_ne _) ?_ (h k x e) _ (fun i hi => t i (by omega))⟩
  rw [← Gluing.scalar_add]
  unfold Gluing.exchange
  congr 1
  abel

/-- The exact mixed identity required by CosetFields. The acting
pair truncates by the already constructed line algebra. -/
theorem mixed {G M : Type} [AddCommGroup G] [Fintype G] [AddCommGroup M] [Module ℂ M]
    {D : Gluing.Fields G A} (C : Gluing.Conformal D) (S : D.P.Solution)
    (E : Fractional.Column.Extension D.P) (T : A →ₗ[ℂ] ℤ → End ℂ M)
    (cut : Truncated T) {i j u v} (hu : D.proj i u = u) (hv : D.proj j v = v)
    (k : G) (x : M)
    (h : Duality (modes D.Y) T u v x
      (Gluing.scalar (-E.F i j k)) (Gluing.scalar (-D.P.O i j - E.F j i k)))
    (l a b : ℤ) :
    (∑ᶠ m, Integral.raw (D := D) E T i j k u v x l a b m) =
      ∑ᶠ m : ℤ, cbz a m • T (mode (D.Y u) (l+m) v) (a+b-m) x := by
  refine identity (modes D.Y) T u v x _ _ ?_ cut h l a b
  obtain ⟨r,t⟩ := C.truncated S u v
  refine ⟨r,fun p hp => ?_⟩
  have z := t p hp
  unfold mode at z
  rw [D.product S i j u v hu hv] at z
  exact (smul_eq_zero.mp z).resolve_left (Gluing.scalar_ne _)

#print axioms mixed
#print axioms braided
end MonsterRoute.Reflection.Single.Crossing
end
