import Alcove
import LatticeAut
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace MonsterRoute
open VOA VOA.CartanLattices VOA.LatGen Alcove

abbrev triple := copies e8 3
def diagonal : triple.carrier := fun _ => rho

theorem rho_norm : B rho rho = 620 := by rw [evalB]; decide

theorem diagonal_norm : triple.form diagonal diagonal = 1860 := by
  change (∑ _ : Fin 3, B rho rho) = 1860
  simp [rho_norm]

def phase (z : ℂˣ) : triple.carrier →+ Additive ℂˣ where
  toFun x := Additive.ofMul (z ^ (triple.form diagonal x))
  map_zero' := by rw [map_zero,zpow_zero]; rfl
  map_add' x y := by rw [map_add,zpow_add]; rfl

def torus : ℂˣ →* Aut (start 3) where
  toFun z := charAut triple (phase z) (copies_even e8_even 3) (copies_pos e8_posDef 3)
  map_one' := by
    have h : phase 1 = 0 := by
      apply AddMonoidHom.ext
      intro a
      change Additive.ofMul ((1:ℂˣ) ^ _) = 0
      rw [one_zpow]; rfl
    apply Aut.ext
    apply LinearEquiv.ext
    intro a
    rw [h]
    exact charLat_zero triple (copies_pos e8_posDef 3) a
  map_mul' z w := by
    have h : phase (z*w) = phase z + phase w := by
      apply AddMonoidHom.ext
      intro a
      change Additive.ofMul ((z*w) ^ (triple.form diagonal a)) = _
      rw [mul_zpow]; rfl
    apply Aut.ext
    apply LinearEquiv.ext
    intro a
    rw [h]
    exact (charLat_comp triple (phase z) (copies_pos e8_posDef 3) (phase w) a).symm

def testRoot : triple.carrier := fun i => if i = 0 then simple 0 else 0

theorem test_pair : triple.form diagonal testRoot = 1 := by
  change (∑ i : Fin 3, B rho (if i = 0 then simple 0 else 0)) = 1
  simp [Fin.sum_univ_three,(data_simple 0).2]

theorem torus_injective : Function.Injective torus := by
  intro z w h
  have eq := congrArg (fun g : Aut (start 3) => g (latStateGen triple 1 testRoot)) h
  change charLat triple (phase z) _ = charLat triple (phase w) _ at eq
  have val (t : ℂˣ) : charVal triple (phase t) testRoot = (t : ℂ) := by
    simp [charVal,phase,test_pair]
  rw [charLat_latStateGen _ _ (copies_pos e8_posDef 3),
      charLat_latStateGen _ _ (copies_pos e8_posDef 3),val,val] at eq
  exact Units.ext (smul_left_injective ℂ (state_ne triple one_ne_zero _) eq)

def zeta : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (30:ℕ))) (Complex.exp_ne_zero _)
def principalShift : Aut (start 3) := torus zeta

theorem shift_period : orderOf principalShift = 30 := by
  rw [principalShift,orderOf_injective torus torus_injective,
    ← orderOf_injective (Units.coeHom ℂ) Units.val_injective zeta]
  exact (Complex.isPrimitiveRoot_exp 30 (by decide)).eq_orderOf.symm

theorem shift_level : (2 * (orderOf principalShift : ℤ)) ∣ triple.form diagonal diagonal := by
  rw [shift_period,diagonal_norm]; decide

#print axioms diagonal_norm
#print axioms shift_period
#print axioms shift_level
end MonsterRoute
