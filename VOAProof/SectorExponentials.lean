import SectorMap

/-! Match every mode of every pure lattice exponential. The Weyl shift
of the mode index is precisely the difference of the two pairings. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open scoped TensorProduct
open VOA.Moonshine VOA.IntegralLattice Canonical
local notation "C" => latticeVOAGen common common_even common_pos
local notation "V" => start 3

theorem translate_charge (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
    (a b : L.carrier) (c : ℂ) (n : ℤ) (v) :
    (latticeVOAGen L ev pd).smul (c • latChargeGen L b) n (translate L a v) =
      translate L a ((latticeVOAGen L ev pd).smul (c • latChargeGen L b)
        (n + L.form b a) v) := by
  rw [PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_smul_left,map_smul]
  congr 1
  change mode (YfullGen L ev pd (wordStateLatGen L [] b)) n _ =
    translate L a (mode (YfullGen L ev pd (wordStateLatGen L [] b)) _ v)
  rw [YfullGen_word,YwordLatGen_nil,mode_apply,mode_apply,translate_exp]
  rw [show -(n + L.form b a)-1+L.form b a = -n-1 by ring]

theorem charge_field (j : ℕ) (a : triple.carrier) (c : ℂ) (n : ℤ) (x) :
    Li.fields j (c • latChargeGen triple a) (30*n-j*F diagonal a) x =
      (V).smul (c • latChargeGen triple a) n x := by
  have g : c • latChargeGen triple a ∈ bigradα triple (0,a) := by
    apply Submodule.smul_mem
    refine ⟨vacuumN triple.rank,?_,rfl⟩
    exact mem_gradingZN_of_gradingWN (vacuumN_mem_gradingWN _)
  have t := Li.at_mode j g n
  change Li.fields j _ (30*n-j*F diagonal a) = _ at t
  rw [t]
  simp only [Int.toNat_zero,zero_add,Finset.range_one,Finset.sum_singleton,
    Nat.cast_zero,sub_zero,show Li.coeff j 0 = 1 by rw [Li.coeff],End.one_apply]
  rfl

theorem exponentials {i : ℕ} (le : i ≤ 30) (a : common.carrier) :
    Matches i (latChargeGen common a) := by
  apply matches_of_charts le
  intro n v
  let j := 30-i
  let d := lattice.form (intoShift a) (displaced j)
  refine ⟨(C).smul (latChargeGen common a) (n+d) v,?_,?_⟩
  · simp only [fromRight,embed,LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [← intoLeech.hom.map_smul,right.hom.map_smul]
    have e : right.f (latChargeGen common a) =
        latCob common lattice intoShift a • latChargeGen lattice (intoShift a) :=
      latMorphC_latChargeGen common lattice intoShift _ a
    rw [e]
    exact congrArg intoLeech.f (translate_charge lattice even pos (displaced j) (intoShift a)
      (latCob common lattice intoShift a) n (right.f v))
  · let b := K.subtype a
    let r := triple.form b (origin j)
    have k : 30*n = 30*(n+d-r) - j*F diagonal b := by
      have t : 30*d = 30*r + j*F diagonal b := pairing j a
      linarith
    change Li.fields j (left.f _) (30*n) (translate triple (origin j) (left.f v)) =
      translate triple (origin j) (left.f _)
    have e : left.f (latChargeGen common a) =
        latCob common triple K.subtype a • latChargeGen triple b :=
      latMorphC_latChargeGen common triple K.subtype _ a
    rw [left.hom.map_smul,e,k,charge_field]
    have t := translate_charge triple (copies_even e8_even 3) (copies_pos e8_posDef 3)
      (origin j) b (latCob common triple K.subtype a) (n+d-r) (left.f v)
    rw [show n+d-r + triple.form b (origin j) = n+d from sub_add_cancel _ _] at t
    exact t

#print axioms exponentials
end MonsterRoute.Neighbour
