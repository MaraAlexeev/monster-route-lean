import MoonshineStep
import VOA.Moonshine.MoonshineLRFiniteAut

namespace MonsterRoute
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

/-- Unconditional construction. This states exactly which structures have
been verified at the two steps, without any assumption about admissibility. -/
theorem constructed_chain :
    (start 3).centralCharge = 24 ∧ leechVOA.centralCharge = 24 ∧
    VnatVOA.centralCharge = 24 ∧
    orderOf principalShift = 30 ∧ Nonempty (ExtendsFixed principalShift leechVOA) ∧
    orderOf leechTheta = 2 ∧ Nonempty (ExtendsFixed leechTheta VnatVOA) ∧
    Infinite (Aut (start 3)) ∧ Infinite (Aut leechVOA) ∧
    VnatVOA.grading 1 = ⊥ ∧ Finite (Aut VnatVOA) :=
  ⟨by rw [charge_start]; norm_num,leechVOA_centralCharge,moon_charge,
    shift_period,⟨Neighbour.shiftEmbedding⟩,inversion_period,⟨inversionEmbedding⟩,
    start_infinite 3 (by decide),leech_infinite,VnatVOA_grading_one,
    ConwayNorton.M8.finite_autVnat⟩

/-- The remaining route problem, specialized to the actual Moonshine VOA.
The separate CFSG file supplies the named group isomorphism. -/
theorem route_with_group {T G : Type} [Group G] (d : Family T (pack VnatVOA))
    (h : Frontier d inversionEmbedding) (iso : Nonempty (G ≃* Aut VnatVOA)) :
    Optimum d G :=
  reduce_route d (discharge d h) ConwayNorton.M8.finite_autVnat iso

#print axioms constructed_chain
#print axioms route_with_group
#check constructed_chain
#check exact_character_minimum
#check Neighbour.isometry_form
#check Neighbour.voa_bijective
#check Neighbour.unique_gluing
#check route_with_group
#print Frontier
end MonsterRoute
