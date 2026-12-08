import SimpleLoops

/-! A transverse second axis has primitive pairing with a self-centralizing
cyclic axis. An orbit central for the second axis then meets the unit. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open SimpleScalars
universe v u
set_option maxHeartbeats 2500000
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    {n : ℕ} [NeZero n] {A B : Phases C (ZMod n)}
    (a : A.Onto) (b : B.Onto) {S : SimpleScalars C}

def Exhausts (A : Phases C (ZMod n)) : Prop :=
  ∀ X : C, Simple X → (∀ i, loop (A.obj i) X = 𝟙 _) → ∃ i, Nonempty (A.obj i ⊗ X ≅ 𝟙_ C)

def Transverse (A B : Phases C (ZMod n)) : Prop :=
  ∀ i j, Nonempty (A.obj i ⊗ B.obj j ≅ 𝟙_ C) → j=0

include a in
theorem central {X} (t : S.Pair (A.obj 1) X 1) : ∀ i, loop (A.obj i) X = 𝟙 _ := by
  intro i
  exact pair_one.mp (by simpa using t.at_index a i : S.Pair (A.obj i) X 1)

include a b in
theorem primitive_pair (one : Simple (𝟙_ C)) (e : A.Exhausts) (d : A.Transverse B)
    {z} (t : S.Pair (A.obj 1) (B.obj 1) z) : IsPrimitiveRoot z n := by
  refine ⟨t.period a (simple_inverse one (B.invertible b _)),?_⟩
  intro k h
  have p := (t.symm.pow b k).symm
  rw [h] at p
  obtain ⟨i,u⟩ := e _ (simple_inverse one (B.invertible b (k:ZMod n))) (central a p)
  exact (ZMod.natCast_eq_zero_iff ..).mp (d i _ u)

include a b in
theorem hits_unit (one : Simple (𝟙_ C)) (S : SimpleScalars C) (e : A.Exhausts)
    (d : A.Transverse B) (X : C) (x : Simple X)
    (c : loop (B.obj 1) X = 𝟙 _) : ∃ j, Nonempty (B.obj j ⊗ X ≅ 𝟙_ C) := by
  obtain ⟨z,t⟩ := S.exists_pair (A.invertible a 1) (simple_inverse one (B.invertible b 1))
  have pr := primitive_pair a b one e d t
  obtain ⟨p,r⟩ := S.exists_pair (A.invertible a 1) x
  have pn := r.period a x
  have nz : p ≠ 0 := fun h => by rw [h,zero_pow (NeZero.ne n)] at pn;exact zero_ne_one pn
  obtain ⟨k,_,h⟩ := pr.eq_pow_of_pow_eq_one (show (p⁻¹)^n=1 by rw [inv_pow,pn,inv_one])
  let j : ZMod n := k
  have m : S.Pair (A.obj 1) (B.obj j ⊗ X) 1 := by
    have u := ((t.symm.pow b k).mul r.symm).symm
    rw [h,inv_mul_cancel₀ nz] at u
    exact u
  obtain ⟨i,⟨f⟩⟩ := e _ (simple_tensor (B.invertible b j) x) (central a m)
  have u : S.Pair (B.obj j ⊗ X) (B.obj 1) 1 := by
    have p : S.Pair (B.obj j) (B.obj 1) 1 := pair_one.mpr (B.loop_self b _ _)
    simpa using p.mul (show S.Pair (B.obj 1) X 1 from pair_one.mpr c).symm
  have w := (((t.at_index a i).mul u).map f).symm
  have eq := w.unique ((pair_one.mpr loop_unit).symm) (B.invertible b _) one
  rw [mul_one] at eq
  have z0 : i = 0 := by
    rw [← ZMod.natCast_zmod_val i]
    exact (ZMod.natCast_eq_zero_iff ..).mpr ((pr.pow_eq_one_iff_dvd _).mp eq)
  subst i
  exact ⟨j,⟨(A.unitAt _).symm ≪≫ f⟩⟩

#print axioms primitive_pair
#print axioms hits_unit
end MonsterRoute.OppositeTensor.Phases
