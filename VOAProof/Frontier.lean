import Normal
import Sectors
import Isometry
import Reduction
import Regular
import Cycles

/-! The precise boundary of the proof, before importing Moonshine. -/
namespace MonsterRoute
open VOA VOA.Moonshine

theorem leech_order {g : Aut (start 3)} (pos : 0 < orderOf g)
    (e : ExtendsFixed g leechVOA) (t : ToralCycle g) : 30 ≤ orderOf g := by
  obtain ⟨r,a,hr,dvd⟩ := cycle_labels e t
  exact (Route.cycle_bound hr a pos dvd).1

variable {T : Type} {M : Obj} (d : Family T M)

/-- Outstanding mathematical obligations, relative to a faithful family
and an actual admissibility predicate. In the Moonshine specialization
'inv' is a concrete conformal embedding proved below in MoonshineStep. -/
structure Frontier (inv : ExtendsFixed leechTheta M.V) : Prop where
  low : ∀ x, d.charge x = 8 ∨ d.charge x = 16 → LatticeModel (d.obj x)
  split : Split d
  fromLeech : ∀ {n y}, d.step d.leech n y → (d.obj y).quiet → y = d.moon
  fromMoon : ∀ {n y}, d.step d.moon n y → y = d.leech ∨ y = d.moon
  shiftAdmissible : d.allowed (pack (start 3)) (pack leechVOA) principalShift Neighbour.shiftEmbedding
  inversionAdmissible : d.allowed (pack leechVOA) M leechTheta inv
  normalForm : ∀ g : Aut (start 3), 0 < orderOf g → ExtendsFixed g leechVOA →
    (∃ d, g = charG d) ∨ RootCycle g

theorem discharge {inv : ExtendsFixed leechTheta M.V} (h : Frontier d inv) : Remaining d where
  low := h.low
  split := h.split
  fromLeech := h.fromLeech
  fromMoon := h.fromMoon
  shift := by
    unfold Family.step
    rw [d.initial,d.lattice]
    have ne : principalShift ≠ 1 := by
      intro eq
      have p := shift_period
      rw [eq,orderOf_one] at p
      contradiction
    exact ⟨principalShift,ne,(show 0 < orderOf principalShift by rw [shift_period]; decide),shift_period.symm,Neighbour.shiftEmbedding,h.shiftAdmissible⟩
  inversion := by
    unfold Family.step
    rw [d.lattice,d.endpoint]
    exact ⟨leechTheta,leechTheta_ne_one,(show 0 < orderOf leechTheta by rw [inversion_period]; decide),
      inversion_period.symm,inv,h.inversionAdmissible⟩
  labels := by
    intro n step
    unfold Family.step at step
    rw [d.initial,d.lattice] at step
    obtain ⟨g,_,pos,rfl,e,_⟩ := step
    have tor : ToralCycle g := by
      rcases h.normalForm g pos e with ⟨d,rfl⟩ | c
      · exact character_cycle d pos
      · exact root_cycle_toral pos c
    exact cycle_labels e tor

#print axioms leech_order
#print axioms discharge
end MonsterRoute
