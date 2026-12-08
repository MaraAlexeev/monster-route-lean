import FixedCofinite
import MoonSummand
import Killing24
import LatticeAut

/-! The nondegenerate pairing of the Leech currents supplies the
odd pair. Its leading coefficient can be normalized to the vacuum.
The two summands of Moonshine are then both controlled. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

theorem leech_pair (sr : StronglyRational leechVOA) : Nonempty (Parity.Pair leechTheta) := by
  obtain ⟨p,pair,_,sep⟩ := pairing_exists leechVOA sr
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot leech_nonzero
  let u : leechVOA.grading 1 := ⟨a,ha⟩
  obtain ⟨v,nz⟩ := sep u (fun z => ne (congrArg Subtype.val z))
  refine ⟨⟨fun x => congrArg (fun f : Aut leechVOA => f x) leechTheta_sq,
    (p u v)⁻¹ • u.val,v.val,?_,inversion_on_currents v,?_,?_⟩⟩
  · rw [map_smul,inversion_on_currents,smul_neg]
  · rw [PreVertexAlgebra.smul_smul_left,pair,inv_smul_smul₀ nz]
  · intro i hi
    rw [PreVertexAlgebra.smul_smul_left]
    have m := leechVOA.smul_mem_grading u.property v.property i
    rw [leechVOA.positivity _ (by omega),Submodule.mem_bot] at m
    rw [m,smul_zero]

theorem leech_fixed_cofinite (sr : StronglyRational leechVOA) : C2Cofinite leechVOAPlus := by
  obtain ⟨p⟩ := leech_pair sr
  exact Parity.fixed_cofinite p sr.c2Cofinite

#print axioms leech_fixed_cofinite
end MonsterRoute.Canonical
