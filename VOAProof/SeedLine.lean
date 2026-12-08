import SeedCycle

/-! The dual cyclic grading propagates to every reconstructed field
by the iterate formula and the same sweep through the simple rows. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.VertexOperatorAlgebra Module Fractional.Column
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {N : ℕ} [NeZero N]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}

def row (P : Blocks (ZMod N) A) (i : ZMod N) : Submodule ℂ A where
  carrier := {x | P.In i x}
  zero_mem' := map_zero _
  add_mem' := fun x y => (map_add (P.p i) _ _).trans (congrArg₂ (·+·) x y)
  smul_mem' := fun c y x => (map_smul (P.p i) c y).trans (congrArg _ x)

variable (V : VertexOperatorAlgebra A) (P : Blocks (ZMod N) A)

def shifts (i : ZMod N) : Submodule ℂ A where
  carrier := {u | ∀ j y, P.In j y → ∀ k, V.smul u k y ∈ row P (i+j)}
  zero_mem' := by
    intro j y _ k
    rw [V.smul_zero_left]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y h g j u m k
    rw [V.smul_add_left]
    exact Submodule.add_mem _ (h j u m k) (g j u m k)
  smul_mem' := by
    intro c x h j u m k
    rw [V.smul_smul_left]
    exact Submodule.smul_mem _ c (h j u m k)

theorem compose {i j : ZMod N} {a b : A} (h : a ∈ shifts V P i) (g : b ∈ shifts V P j)
    (k : ℤ) : V.smul a k b ∈ shifts V P (i+j) := by
  intro r x m n
  rw [VertexOperatorAlgebra.mode_iterate]
  have sum {f : ℕ → A} (mem : ∀ d, f d ∈ row P (i+j+r)) : ∑ᶠ d, f d ∈ row P (i+j+r) := by
    by_cases fin : (Function.support f).Finite
    · rw [finsum_eq_sum_of_support_subset f (s := fin.toFinset) (by simp)]
      exact Submodule.sum_mem _ fun d _ => mem d
    rw [finsum_of_infinite_support fin]
    exact Submodule.zero_mem _
  apply sum
  intro d
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
  · rw [add_assoc]
    exact h _ _ (g r x m _) _
  · rw [add_comm i j,add_assoc]
    exact g _ _ (h r x m _) _

namespace Cycle
variable (D : Cycle U t vac T N) (C : Stress (insert t U) vac T)
abbrev algebra := D.system.build C

theorem action (a) (h : a ∈ insert t U) (k x) :
    (D.algebra C).smul (a 0 vac) k x = mode a k x := by
  change mode (D.system.Y _) k x = _
  rw [D.system.given (D.seed _ h)]

theorem conservation (i j : ZMod N) (x y) (m : D.toBlocks.In i x) (n : D.toBlocks.In j y) (k : ℤ) :
    D.toBlocks.In (i+j) ((D.algebra C).smul x k y) := by
  let V := D.algebra C
  have start : vac ∈ shifts V D.toBlocks 0 := by
    intro r z hz l
    change mode (V.Y V.vacuum) l z ∈ _
    rw [V.vacuum_Y,mode_apply,zero_add]
    by_cases e : -l-1 = 0
    · simpa [e] using (show z ∈ row D.toBlocks r from hz)
    simp [e]
  have all := D.sweep (shifts V D.toBlocks) 0 ⟨vac,D.unit,start,D.live⟩
  suffices x ∈ shifts V D.toBlocks i from this _ _ n k
  refine all ?_ ?_ i x m
  · intro a ha r l z _ hz
    have s : a 0 vac ∈ shifts V D.toBlocks 0 := by
      intro b w hw q
      rw [zero_add,D.action C a (Set.mem_insert_of_mem _ ha)]
      exact D.neutral a ha b w hw q
    have f := compose V _ s hz l
    rw [zero_add,D.action C a (Set.mem_insert_of_mem _ ha)] at f
    exact f
  · intro r l z _ hz
    have s : t 0 vac ∈ shifts V D.toBlocks 1 := by
      intro b w hw q
      rw [add_comm,D.action C t (Set.mem_insert _ _)]
      exact D.move b w hw q
    have f := compose V _ s hz l
    rw [add_comm (1:ZMod N),D.action C t (Set.mem_insert _ _)] at f
    exact f

def line (w : C.w ∈ U) : Line (D.algebra C) N where
  toBlocks := D.toBlocks
  unit := D.unit
  stress := by
    change D.toBlocks.In 0 (C.w 0 vac)
    simpa only [mode_apply,neg_neg,sub_self] using D.neutral C.w w 0 vac D.unit (-1)
  product := fun x y => D.conservation C _ _ _ _ x y

#print axioms line
end Cycle
end MonsterRoute.Seeds
