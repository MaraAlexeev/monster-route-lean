import MixedConstruction
import RawRegularity

/-! Remove even the assumption about the representation theory of the
built mixed extension. Two linear span tests on the original fields
suffice. Primarity at weight one follows from the neutral embedding. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic.LineAndColumn
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {g h : Aut leechVOA} {n : ℕ} [NeZero n]
    {D : Gluing.Fields (ZMod (2*n)) A} {C : Gluing.Conformal D}
    (B : LineAndColumn g h n C M) {Y : Obj} {e : ExtendsFixed g Y.V}

include B
theorem primary (hh : (g*h)^n = h) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (x : A) (hx : x ∈ C.grading 1) : mode (D.Y C.ω) 2 x = 0 := by
  have pn : 0 < 2*n := NeZero.pos _
  obtain ⟨s⟩ := Gluing.normalize_cycle pn D.P B.iso
  let L := normalizedLine C s
  let I := B.base s (primitive pn)
  have zero : D.proj 0 x = 0 := by
    obtain ⟨u,hu⟩ := (B.neutral _).mp (D.idem 0 x)
    have m : u ∈ (fixedTheory (g*h)).grading 1 := by
      rw [VOA.Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
      apply I.j.inj
      rw [I.j.hom.map_L I.j.conformal,map_smul]
      have grade : I.j.f u ∈ (C.build s).grading 1 := hu.symm ▸ (C.project 0 _ _ hx)
      exact (C.build s).L_zero_grading _ grade
    have t := aut_fixed_power (show (g*h) u.val = u.val from u.property _ (Subgroup.mem_zpowers _)) n
    rw [hh,neg u.val m] at t
    rw [← hu,show u = 0 from Subtype.ext (neg_fixed_zero _ t),map_zero]
  rw [← D.total x,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases z : i = 0
  · rw [z,zero,map_zero]
  let y := mode (D.Y C.ω) 2 (D.proj i x)
  have m : y ∈ C.grading 0 := C.weight _ C.stress_mem _ (C.project _ _ _ hx) 2
  obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp (C.vac_grade.le m)
  have h : D.proj i y = y := by
    simpa only [y,mode,zero_add] using D.shifts 0 i _ _ C.stress_zero (D.idem i x) (-2-1)
  change y = 0
  rw [← h,← e,map_smul,← C.vac_zero,D.off i 0 z,smul_zero]

theorem compare_raw (test : ZhuTest.RawTest C)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) : point Y = moonPoint := by
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have vac : C.vac ≠ 0 := by
    intro z
    have e : (fixedTheory (g*h)).vacuum = 0 := B.inj (B.unit.trans (z.trans (map_zero B.j).symm))
    exact leech_good.1 (congrArg Subtype.val e)
  exact B.compare (ZhuTest.raw_regular C test vac (B.primary hh neg)) hy cy quiet odd comm oh neg

#print axioms compare_raw
end MonsterRoute.Canonical.Quartic.LineAndColumn
