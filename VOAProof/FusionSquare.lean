import FusionLive
import SquareWindow

/-! The two interior arrows can be taken from ordinary fusion spaces.
No primary, support, nonvanishing-on-current or locality checks
remain for those arrows. The same square cutoff works on both
entire spaces at once. -/
noncomputable section
namespace MonsterRoute.Seeds.Model
open VOA Module Pairing
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {D : Rows C 6} {E : Old C W} {P : Pairing C} (F : Six D E P)
    (R : Model D E 1) (S : Model D E 2) (Z : Model D E 3)

abbrev First := Space R R S
abbrev Second := Space R S Z

def joint (m : ℤ) : (First R S × Second R S Z) →ₗ[ℂ] End ℂ A :=
  (value R R S (R.q F.current) m).comp (LinearMap.fst _ _ _) +
  (value R S Z (R.q F.current) m).comp (LinearMap.snd _ _ _)

def combined (Y : First R S) (X : Second R S Z) : Pairing.Part C where
  J := fun m => joint F R S Z m (Y,X)
  primary := by
    intro k m
    change ⁅C.L k,value R R S _ m Y + value R S Z _ m X⁆ = _ • (_ + _)
    rw [lie_add,primary R R S F,primary R S Z F,smul_add]
    rfl

private theorem dead {i j l : ZMod 6} (S : Model D E i) (Z : Model D E j)
    (Y : Space R S Z) (ne : i ≠ l) (x) (h : D.toBlocks.In l x) (m) :
    value R S Z (R.q F.current) m Y x = 0 := by
  change Z.j (Y.val _ _ (S.q x)) = _
  rw [S.off _ ne _ h,map_zero,map_zero]

def arrows (Y : First R S) (X : Second R S Z) (ny : Y ≠ 0) (nx : X ≠ 0) :
    Interior D E where
  K := combined F R S Z Y X
  shift := by
    intro i x h
    change D.toBlocks.In _ ((value R R S _ 1 Y + value R S Z _ 1 X) x)
    rw [LinearMap.add_apply]
    apply (row D.toBlocks _).add_mem
    · by_cases e : 1 = i
      · subst i;exact S.inside _
      rw [dead F R R S Y e x h];exact Submodule.zero_mem _
    · by_cases e : 2 = i
      · subst i;exact Z.inside _
      rw [dead F R S Z X e x h];exact Submodule.zero_mem _
  live := by
    intro i h
    rcases h with rfl|rfl
    · obtain ⟨x,h,n⟩ := live R R S F ny
      refine ⟨x,h,?_⟩
      change (value R R S _ 1 Y + value R S Z _ 1 X) x ≠ 0
      rw [LinearMap.add_apply,dead F R S Z X (by decide : (2:ZMod 6) ≠ 1) x h,add_zero]
      exact n
    · obtain ⟨x,h,n⟩ := live R S Z F nx
      refine ⟨x,h,?_⟩
      change (value R R S _ 1 Y + value R S Z _ 1 X) x ≠ 0
      rw [LinearMap.add_apply,dead F R R S Y (by decide : (1:ZMod 6) ≠ 2) x h,zero_add]
      exact n
  off := by
    intro i n x h
    change (value R R S _ 1 Y + value R S Z _ 1 X) x = 0
    rw [LinearMap.add_apply,dead F R R S Y (fun e => n (Or.inl e.symm)) x h,
      dead F R S Z X (fun e => n (Or.inr e.symm)) x h,add_zero]
  local_old := fun u => VOA.Local.symm (Reconstruction.Local.add_left
    (local_old R R S F Y u).symm (local_old R S Z F X u).symm)

theorem window (fin : C2Cofinite W) :
    ∃ b : ℕ, ∀ (Y : First R S) (X : Second R S Z) (ny : Y ≠ 0) (nx : X ≠ 0),
      let I := arrows F R S Z Y X ny nx
      F.Square I ↔ ∀ d : ℤ, 0 ≤ d → d < b → ∀ x ∈ C.grade d,
        defect P (F.forward I) x = 0 := by
  let _ := finite R R S fin
  let _ := finite R S Z fin
  obtain ⟨b,t⟩ := F.square_window (H := First R S × Second R S Z) (joint F R S Z)
  exact ⟨b,fun y x _ _ => t _ ⟨(y,x),fun _ => rfl⟩⟩

#print axioms arrows
#print axioms window
end MonsterRoute.Seeds.Model
