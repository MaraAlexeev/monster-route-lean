import SeedVOA
import LineTurn

/-! One moving field suffices on a cycle of simple neutral modules.
On each row a single nonzero adjacent coefficient is enough. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.Reconstruction Module Fractional.Column
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {N : ℕ} [NeZero N]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}

structure Cycle (U : Set (FormalDist (End ℂ A))) (t : FormalDist (End ℂ A))
    (vac : A) (T : End ℂ A) (N : ℕ) [NeZero N] extends Blocks (ZMod N) A where
  identity : ∃ a ∈ U, a 0 vac = vac
  live : vac ≠ 0
  unit : toBlocks.In 0 vac
  tv : T vac = 0
  pair : ∀ a ∈ U, ∀ b ∈ U, Local a b
  cross : ∀ a ∈ U, Local a t
  commute : ∀ p q, Commute (t p) (t q)
  field : ∀ a ∈ insert t U, IsField a
  create : ∀ a ∈ insert t U, ∀ q : ℤ, q < 0 → a q vac = 0
  cov : ∀ a ∈ insert t U, Reconstruction.DCovariant T a
  neutral : ∀ a ∈ U, ∀ i x, toBlocks.In i x → ∀ k, toBlocks.In i (mode a k x)
  move : ∀ i x, toBlocks.In i x → ∀ k, toBlocks.In (i+1) (mode t k x)
  jump : ∀ i, ∃ x, toBlocks.In i x ∧ ∃ k, mode t k x ≠ 0
  simple : ∀ i (P : Submodule ℂ A), (∀ a ∈ U, ∀ k x, toBlocks.In i x → x ∈ P → mode a k x ∈ P) →
    (∃ x, toBlocks.In i x ∧ x ∈ P ∧ x ≠ 0) → ∀ x, toBlocks.In i x → x ∈ P

namespace Cycle
variable (D : Cycle U t vac T N)

include D in
theorem pairs : ∀ a ∈ insert t U, ∀ b ∈ insert t U, Local a b := by
  rintro a (rfl|ha) b (rfl|hb)
  · apply local_of_bracketDist_eq_zero
    apply FormalDist₂.ext
    intro p q
    rw [bracketDist_apply,(D.commute p q).eq,sub_self]
    rfl
  · exact (D.cross _ hb).symm
  · exact D.cross _ ha
  · exact D.pair _ ha _ hb

include D in
theorem seed (a) (h : a ∈ insert t U) : Family (insert t U) vac T a :=
  ⟨D.field a h,D.create a h,D.cov a h,fun _ z => z a h⟩

theorem sweep (P : ZMod N → Submodule ℂ A) (i : ZMod N)
    (start : ∃ x, D.toBlocks.In i x ∧ x ∈ P i ∧ x ≠ 0)
    (base : ∀ a ∈ U, ∀ j k x, D.toBlocks.In j x → x ∈ P j → mode a k x ∈ P j)
    (step : ∀ j k x, D.toBlocks.In j x → x ∈ P j → mode t k x ∈ P (j+1)) :
    ∀ j x, D.toBlocks.In j x → x ∈ P j := by
  have all (m : ℕ) : ∀ x, D.toBlocks.In (i+m) x → x ∈ P (i+m) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      exact D.simple i _ (fun a h => base a h i) start
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc]
      obtain ⟨x,h,k,n⟩ := D.jump (i+m)
      exact D.simple _ _ (fun a ha => base a ha _) ⟨_,D.move _ _ h k,step _ _ _ h (ih _ h),n⟩
  intro j
  have h := all (j-i).val
  rw [ZMod.natCast_zmod_val,show i + (j-i) = j by abel] at h
  exact h

include D in
theorem system : System (insert t U) vac T where
  pairs := D.pairs
  seeds := D.seed
  tv := D.tv
  span := by
    let K := space (insert t U) vac T
    have v : vac ∈ K := by
      obtain ⟨a,m,e⟩ := D.identity
      exact e ▸ state (D.seed a (Set.mem_insert_of_mem _ m))
    have all := D.sweep (fun _ => K) 0 ⟨vac,D.unit,v,D.live⟩
      (fun a ha _ k _ _ h => stable D.pairs (D.seed _ (Set.mem_insert_of_mem _ ha)) k h)
      (fun _ k _ _ h => stable D.pairs (D.seed _ (Set.mem_insert _ _)) k h)
    exact top_unique (fun x _ => D.toBlocks.total_of_add x (· ∈ K)
      (fun _ _ => K.add_mem) (fun i => all _ _ (D.same i x)))

#print axioms system
end Cycle
end MonsterRoute.Seeds
