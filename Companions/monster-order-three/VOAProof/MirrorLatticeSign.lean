import MirrorCrossSign

/-! The primitive lattice self-pair has leading power 1/(2n).
We read the next coefficients directly in LeanVOA's glue lattice,
so the argument also works at n=1. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.IntegralLattice VOA.LatGen HeisenbergN
open VOA.Classification.COne VOA.Classification.COne.LatMod VOA.Huang.LatInt
open VOA.Huang.BraidingSkew VOA.LatGen.Triplet
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]

private theorem above (k : ℕ) (h : k ≠ 0) :
    latticeIntwModes n (NeZero.pos n) 1 1 (-((1:ℂ)*1/(2*n))-1+k)
      (isoE n 1 (glueJ n 1) (latVacuumGen (latP n)))
      (isoE n 1 (glueJ n 1) (latVacuumGen (latP n))) = 0 := by
  let N := glueLat n 1
  let a := glueJ n 1
  let m := -N.form a a - 1 + k
  have e : -((1:ℂ)*1/(2*n))-1+k =
      (m:ℂ) + sval (latP n) N (glueIota n 1) a a := by
    unfold m a N
    rw [sval_eq _ _ _ (glueLat_posDef n (NeZero.pos n) 1),lamShift_mul_rankOne n (NeZero.pos n) 1 1]
    push_cast
    ring
  have vac : shiftEmb (latP n) N (glueIota n 1) a (latVacuumGen (latP n)) = latChargeGen N a := by
    rw [latVacuumGen,shiftEmb_latStateGen,map_zero,zero_add,vacuumN,fockMap_one]
    rfl
  rw [latticeIntwModes,transportModes_apply,LinearEquiv.symm_apply_apply,
    e,latIntw_intCast_add,Zmode_apply]
  have zero : (latticeVOAGen N (glueLat_even n 1) (glueLat_posDef n (NeZero.pos n) 1)).smul
      (latChargeGen N a) m (latChargeGen N a) = 0 := by
    change (latticeVOAGen N (glueLat_even n 1) (glueLat_posDef n (NeZero.pos n) 1)).smul
      (latChargeGen N a) m (latStateGen N (vacuumN (rank N)) a) = 0
    rw [latVOA_smul_latChargeGen_state,EEVec_vacuum,ite_eq_right (by unfold m;omega)]
    simp [latStateGen]
  erw [vac,zero]
  simp

theorem lattice_sign (J : Op (lattice n 1) (lattice n 1) (lattice n (1+1))) (live : J ≠ 0)
    {d : ℂ} (test : SwapTest d J J) : d = Complex.exp (turn/(4*n)) := by
  let I : Op (lattice n 1) (lattice n 1) (lattice n (1+1)) :=
    latticeIntertwiner n (NeZero.pos n) 1 1
  have i : I ≠ 0 := latticeIntertwiner_ne_zero n (NeZero.pos n) 1 1
  have e := self_sign I J (lattice_spans I i) test (lattice_spans J live) _ _
    (latticeIntwModes_leading_ne_zero n (NeZero.pos n) 1 1) (by simpa only [Int.cast_one] using! above (n := n))
  rw [e,omegaPhase,turn,Int.cast_one]
  congr 1
  ring

#print axioms lattice_sign
end MonsterRoute.Reflection.Single.Series
end
