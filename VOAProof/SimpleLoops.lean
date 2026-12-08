import FullReturns

/-! Characters on arbitrary simple modules. Only scalar endomorphisms
of simples are used. The other tensor factor is always invertible. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
universe v u
set_option maxHeartbeats 2200000
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]

structure SimpleScalars (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C] where
  value : End (𝟙_ C) →* ℂ
  inj : Function.Injective value
  scalar : ∀ X : C, Simple X → Function.Bijective (fun s => act s X)

theorem simple_tensor {X Y : C} (x : HasInverse X) (y : Simple Y) : Simple (X ⊗ Y) := by
  obtain ⟨_,⟨i⟩⟩ := x
  exact simple_obj (leftEquiv ((β_ _ _) ≪≫ i) i).functor Y

namespace SimpleScalars
variable (S : SimpleScalars C) {X Y Z U : C} {p q : ℂ}

def Pair (X Y : C) (p : ℂ) : Prop := ∃ s, S.value s = p ∧ loop X Y = act s _

theorem exists_pair (x : HasInverse X) (y : Simple Y) : ∃ p, S.Pair X Y p := by
  obtain ⟨s,h⟩ := (S.scalar _ (simple_tensor x y)).2 (loop X Y)
  exact ⟨_,s,rfl,h.symm⟩

variable {S}

theorem Pair.unique (h : S.Pair X Y p) (k : S.Pair X Y q) (x : HasInverse X) (y : Simple Y) :
    p=q := by
  obtain ⟨s,rfl,t⟩ := h
  obtain ⟨u,rfl,v⟩ := k
  exact congrArg S.value ((S.scalar _ (simple_tensor x y)).1 (t.symm.trans v))

theorem Pair.symm (h : S.Pair X Y p) : S.Pair Y X p := by
  obtain ⟨s,m,t⟩ := h
  exact ⟨s,m,swap t⟩

theorem Pair.map (h : S.Pair X Y p) (i : X ≅ Z) : S.Pair Z Y p := by
  obtain ⟨s,m,t⟩ := h
  exact ⟨s,m,transport i t⟩

theorem Pair.mul (h : S.Pair X Z p) (k : S.Pair Y Z q) : S.Pair (X ⊗ Y) Z (p*q) := by
  obtain ⟨s,rfl,t⟩ := h
  obtain ⟨a,rfl,b⟩ := k
  exact ⟨a*s,by rw [map_mul,mul_comm],product t b⟩

theorem pair_one : S.Pair X Y 1 ↔ loop X Y = 𝟙 _ := by
  constructor
  · rintro ⟨s,e,h⟩
    rw [S.inj (e.trans (map_one S.value).symm),unit] at h
    exact h
  · exact fun e => ⟨1,map_one _,e.trans unit.symm⟩

variable {n : ℕ} [NeZero n] {A : Phases C (ZMod n)}

omit [NeZero n] in
theorem Pair.pow (h : S.Pair (A.obj 1) X p) (a : A.Onto) (k : ℕ) :
    S.Pair (A.obj (k:ZMod n)) X (p^k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,pow_zero]
    exact (pair_one.mpr (loop_unit (Z:=X))).map A.one
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    exact (ih.mul h).map (@asIso _ _ _ _ _ (A.strong a _ _ _ rfl))

theorem Pair.at_index (h : S.Pair (A.obj 1) X p) (a : A.Onto) (i : ZMod n) :
    S.Pair (A.obj i) X (p^i.val) := by
  simpa only [ZMod.natCast_zmod_val] using h.pow a i.val

omit [NeZero n] in
theorem Pair.period (h : S.Pair (A.obj 1) X p) (a : A.Onto) (x : Simple X) : p^n=1 := by
  have t := h.pow a n
  rw [ZMod.natCast_self] at t
  exact t.unique ((pair_one.mpr (loop_unit (Z:=X))).map A.one) (A.invertible a _) x

#print axioms Pair.period
end SimpleScalars
end MonsterRoute.OppositeTensor
