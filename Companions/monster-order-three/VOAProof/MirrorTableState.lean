import MirrorNeutral

/-! Creation and translation on the acting list. Fractional offsets
cancel in the derivative before summing over the finitely many rows. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Crossing Canonical.Subdivision
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (D : Packet (family (U := U) L 0) A) (F : Table (U := U) L 0) (B : UnitsAt (U := U) L)

def Creates {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (I : Field P Q P) (v : Q) : Prop :=
  ∀ u, I.atPower 0 u v = u ∧ ∀ k, k < 0 → I.atPower k u v = 0

def RightUnit : Prop :=
  ∀ i, let e := F i 0 i (add_zero i)
       Creates (shifted e.first e.p) (B.a U.V.vacuum) ∧
       Creates (shifted e.second (-e.p)) (B.b (rankOne n).vacuum)

theorem creates (h : RightUnit F B) (x) :
    power D D (listFields F) 0 x (vacuum D B) = x ∧
    ∀ k, k < 0 → power D D (listFields F) k x (vacuum D B) = 0 := by
  refine D.by_tensor (fun y => power D D (listFields F) 0 y (vacuum D B) = y ∧
    ∀ k, k < 0 → power D D (listFields F) k y (vacuum D B) = 0) (by simp) ?_ ?_ x
  · rintro u v ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by simp [a,c],fun k e => by simp [b k e,d k e]⟩
  intro i u b
  obtain ⟨a,c⟩ := (h i).1 u
  obtain ⟨d,e⟩ := (h i).2 b
  obtain ⟨g,f⟩ := first _ _ c e
  change power D D (listFields F) 0 _ (D.inc 0 (B.a U.V.vacuum ⊗ₜ[ℂ] B.b (rankOne n).vacuum)) = _ ∧
    ∀ k, k < 0 → power D D (listFields F) k _ (D.inc 0
      (B.a U.V.vacuum ⊗ₜ[ℂ] B.b (rankOne n).vacuum)) = 0
  constructor
  · erw [specified D D _ _ _ i (add_zero i),list_output,Edge.field,Field.pure,Field.coeff,g,a,d]
  intro k z
  erw [specified D D _ _ _ i (add_zero i),list_output,Edge.field,Field.pure,Field.coeff,f k z,map_zero]

def stress := action D D (listFields F)
  (fixedMap D B U.V.conformalVector + latticeMap D B (rankOne n).conformalVector) 0

theorem stress_pure (h : Neutral F B) (i u b) :
    stress D F B (D.inc i (u ⊗ₜ[ℂ] b)) =
    D.inc i ((((Row (U := U) L 0 i).isMod.Lm1.rTensor (Lat n 0 i).carrier) +
      (Lat n 0 i).isMod.Lm1.lTensor (Row (U := U) L 0 i).carrier) (u ⊗ₜ[ℂ] b)) := by
  have r := restrictions D D F B h
  erw [stress,map_add,Pi.add_apply,LinearMap.add_apply,← r.left,r.right,
    LinearMap.add_apply,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,map_add]
  rfl

theorem translates (h : Neutral F B) (x) :
    fields D D (listFields F) (stress D F B x) = deriv (fields D D (listFields F) x) := by
  apply FormalDist.ext
  intro k
  rw [deriv_apply,← Int.cast_smul_eq_zsmul ℂ,Int.cast_add,Int.cast_one]
  apply LinearMap.ext
  intro y
  rw [LinearMap.smul_apply]
  let m := power D D (listFields F)
  change m k (stress D F B x) y = ((k:ℂ)+1) • m (k+1) x y
  refine D.by_tensor (fun x => m k (stress D F B x) y = ((k:ℂ)+1) • m (k+1) x y)
    (by simp) (fun x z a b => by simp only [map_add,LinearMap.add_apply,smul_add,a,b]) ?_ x
  intro i u b
  rw [stress_pure D F B h]
  let z := (((Row (U := U) L 0 i).isMod.Lm1.rTensor (Lat n 0 i).carrier) +
      (Lat n 0 i).isMod.Lm1.lTensor (Row (U := U) L 0 i).carrier) (u ⊗ₜ[ℂ] b)
  refine D.by_tensor (fun y => m k (D.inc i z) y = ((k:ℂ)+1) • m (k+1) (D.inc i (u ⊗ₜ[ℂ] b)) y)
    (by simp) (fun _ _ a b => by simp only [map_add,smul_add,a,b]) ?_ y
  intro j v f
  unfold m
  rw [on_pair,on_pair,← map_smul]
  exact congrArg (D.inc (i+j)) (translation (F i j _ rfl).first (F i j _ rfl).second
    (F i j _ rfl).p (u ⊗ₜ[ℂ] b) (v ⊗ₜ[ℂ] f) k)

#print axioms creates
#print axioms translates
end MonsterRoute.Reflection.Single.Series
end
