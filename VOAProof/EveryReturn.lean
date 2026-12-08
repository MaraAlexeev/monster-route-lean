import PrimeReturns
import LatticeEigenvalue

/-! Source-only recognition of every return from Moonshine.
It suffices to look at the first twist of the given generator. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

theorem detects_return (checked : CheckedPeriods)
    {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (cy : Cyclic N e)
    (back : point Y = leechPoint) : reads_current a N := by
  obtain ⟨j,bij⟩ := same.mp back
  obtain ⟨pn,ord,z,b,pr,oz,fix,sec⟩ := cy
  obtain ⟨rev⟩ := reverse_copy (Y := Y) (e := e) fix
  have pos : 0 < N := by omega
  have per : (j.push bij z)^N = 1 := by rw [← oz,← j.push_order bij,pow_orderOf_eq_one]
  have free := Lifts.free_of_quiet (rev.comp (j.backFixed bij z)) (quiet_iff.mp quiet_moon)
  obtain ⟨x,hx,hb,nz⟩ := primitive_current_of_check checked pos ((j.push_order bij z).trans oz)
    free (no_fixed_currents pos per free) pr
  let y := (j.inverse bij).f x
  have jy : j.f y = x := (LinearEquiv.ofBijective j.f bij).apply_symm_apply _
  have hz : z y = b^1 • y := j.inj (by rw [← j.push_apply bij,map_smul,jy,pow_one]; exact hb)
  have ne : y ≠ 0 := fun h => nz (jy.symm.trans (by rw [h,map_zero]))
  have t := sector_reads pos (show a^N = 1 from ord ▸ pow_orderOf_eq_one a)
    moon_good.2.1 moon_good.2.2 (sec 1 (by decide) pn) ((j.inverse bij).grade 1 hx) hz ne
  rwa [pow_one] at t

theorem return_by_check (checked : CheckedPeriods)
    {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (hy : Good Y) (cy : Cyclic N e) :
    point Y = leechPoint ↔ reads_current a N :=
  ⟨detects_return checked cy,fun t => (return_iff hy cy).mpr (current_survives moon_good cy t)⟩

#print axioms return_by_check
end MonsterRoute.Canonical
