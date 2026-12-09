import MirrorTable

/-! Only the ordinary factor intertwiners with neutral source require
normalization. The tensor fields then have the prescribed restrictions. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Crossing Canonical.Subdivision
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {t : ℤ}

structure UnitsAt (L : Label n → LWModule U.V) where
  a : U.A →ₗ[ℂ] (Row (U := U) L 0 0).carrier
  b : Lattice.Lat n →ₗ[ℂ] (Lat n 0 0).carrier

variable (D : Packet (family (U := U) L 0) A) (R : Packet (family (U := U) L t) M)
    (G : Table (U := U) L t) (B : UnitsAt (U := U) L)

def fixedMap : U.A →ₗ[ℂ] A :=
  (D.inc 0).comp (((TensorProduct.mk ℂ _ _).flip (B.b (rankOne n).vacuum)).comp B.a)

def latticeMap : Lattice.Lat n →ₗ[ℂ] A :=
  (D.inc 0).comp ((TensorProduct.mk ℂ _ _ (B.a U.V.vacuum)).comp B.b)

def vacuum : A := fixedMap D B U.V.vacuum

/-- In powers of z, normalization of the neutral arrow is the ordinary
module action at mode −k−1, in each theory separately. -/
def Neutral : Prop :=
  ∀ j, let e := G 0 j j (zero_add j)
       (∀ k u, (shifted e.first e.p).atPower k (B.a u) =
         mode ((Row (U := U) L t j).isMod.YM u) (-k-1)) ∧
       (∀ k b, (shifted e.second (-e.p)).atPower k (B.b b) =
         mode ((Lat n t j).isMod.YM b) (-k-1))

theorem restrictions (h : Neutral G B) :
    Restriction (U := U) L t R (fun u => action D R (listFields G) (fixedMap D B u))
      (fun b => action D R (listFields G) (latticeMap D B b)) := by
  constructor
  · intro j u k v f
    change _ = power D R (listFields G) (-k-1)
      (D.inc 0 (B.a u ⊗ₜ[ℂ] B.b (rankOne n).vacuum)) _
    erw [specified D R _ _ _ j (zero_add j),list_output,Edge.field,Field.pure,Field.coeff,tensorCoeff,
      finsum_eq_single _ (-k-1)]
    · rw [(h j).1,(h j).2,(Lat n t j).isMod.vacuum_YM,mode_one,ite_eq_left (by omega),
        show -(-k-1)-1=k by omega]
      rfl
    intro i ne
    rw [(h j).2,(Lat n t j).isMod.vacuum_YM,mode_one,ite_eq_right (by omega)]
    simp
  · intro j b k v f
    change power D R (listFields G) (-k-1)
      (D.inc 0 (B.a U.V.vacuum ⊗ₜ[ℂ] B.b b)) _ = _
    erw [specified D R _ _ _ j (zero_add j),list_output,Edge.field,Field.pure,Field.coeff,tensorCoeff,
      finsum_eq_single _ (0:ℤ)]
    · rw [(h j).1,(h j).2,(Row (U := U) L t j).isMod.vacuum_YM,mode_one,ite_eq_left (by omega),
        show -(-k-1-0)-1=k by omega]
      rfl
    intro i ne
    rw [(h j).1,(Row (U := U) L t j).isMod.vacuum_YM,mode_one,ite_eq_right (by omega)]
    simp

theorem vacuum_modes (h : Neutral G B) (k : ℤ) :
    action D R (listFields G) (vacuum D B) k = if k = -1 then 1 else 0 := by
  apply LinearMap.ext
  refine R.by_tensor _ (by simp) (fun _ _ a b => by rw [map_add,map_add,a,b]) ?_
  intro j v f
  rw [vacuum,← (restrictions D R G B h).left,(Row (U := U) L t j).isMod.vacuum_YM,mode_one]
  split <;> simp

#print axioms restrictions
#print axioms vacuum_modes
end MonsterRoute.Reflection.Single.Series
end
