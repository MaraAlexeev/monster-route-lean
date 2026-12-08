import ReadAxes
import CalibratedAxes

/-! Take the coprime join of two selected old axes. Its first pairing
and all its integral weights follow from ordinary comparison. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor OppositeTensor.Phases
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} [NeZero n] {g h : Aut leechVOA}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {R : Realization (fixedTheory (g*h)) C} {S : SimpleScalars C} (K : OrdinaryComparison R S)
    (s : Scalars R) (same : s.value=S.value) (models : Presents K (2*n))
    {A : Phases C (ZMod (2*n))} {a : A.Onto} (B : Phases.Axis A a R leechVOA)
    (base : ∀ u, B.split.put 0 (B.base u) = u.val) (mark : B.Marked (g*h))
    (c : C2Cofinite (fixedTheory (g*h))) (ord : orderOf (g*h)=2*n)
    (sep : Axis.Separates (g*h) (2*n)) {Y : Obj} {e : ExtendsFixed g Y.V}
    {f : ExtendsFixed h VnatVOA}

omit [NeZero n] in
theorem powers (odd : Odd n) (comm : Commute g h) (og : orderOf g=n) (oh : orderOf h=2) :
    (g*h)^(n+1)=g ∧ (g*h)^n=h := by
  have q : h^2=1 := by rw [← oh,pow_orderOf_eq_one]
  have t : (g*h)^n=h := by
    rw [comm.mul_pow,← og,pow_orderOf_eq_one,one_mul,og]
    obtain ⟨k,z⟩ := odd
    rw [z,pow_succ,pow_mul,q,one_pow,one_mul]
  exact ⟨by rw [pow_succ,t,← mul_assoc,← comm.eq,mul_assoc,← pow_two,q,mul_one],t⟩

include same models base mark c ord sep in
theorem join_reads (odd : Odd n) (comm : Commute g h)
    (hy : Good Y) (cy : Cyclic n e) (mo : Cyclic 2 f) :
    ∃ (F : Phases C (ZMod n)) (H : Phases C (ZMod 2)) (u : F.Onto) (v : H.Onto),
      let P := (axes odd F H u v).pull (indices n)
      let p := (axes odd F H u v).pull_onto (indices n) (onto_axes odd F H u v)
      S.Pair (A.obj 1) (P.obj 1) ((Fractional.root (2*n))⁻¹) ∧
      ∀ i, ∃ d : ℤ, (P.row p R i).h=d := by
  obtain ⟨z,oz,I,t⟩ := common_copy_over leech_good hy cy comm mo.2.1 mo.1 odd.coprime_two_right
  have other : ∃ w : Aut VnatVOA, orderOf w = 2*n ∧
      ∃ J : FixedCopy (fixedTheory (g*h)) w, overBase (X := pack leechVOA) (Y := pack VnatVOA) f J := by
    rw [comm.eq]
    exact common_copy_over leech_good moon_good mo comm.symm cy.2.1 cy.1 odd.coprime_two_right.symm
  obtain ⟨w,ow,J,d⟩ := other
  obtain ⟨ge,he⟩ := powers odd comm cy.2.1 mo.2.1
  obtain ⟨l,k,b⟩ := crt_orders odd
  obtain ⟨F,u,x,m⟩ := axis_from_read K s same models B base mark c ord sep hy
    (oz.trans (mul_comm ..)) I t cy (dvd_mul_left _ _) ge l k (by omega)
  obtain ⟨H,v,y,q⟩ := axis_from_read K s same models B base mark c ord sep moon_good
    ow J d mo (dvd_mul_right _ _) he dvd_rfl b (NeZero.pos _)
  let P := (axes odd F H u v).pull (indices n)
  let p := (axes odd F H u v).pull_onto (indices n) (onto_axes odd F H u v)
  refine ⟨F,H,u,v,?_,?_⟩
  · have pair := (x.symm.mul y.symm).symm
    rw [← mul_inv,← pow_add,show n+1+n=2*n+1 by omega,pow_succ,
      (Fractional.primitive (NeZero.pos (2*n))).pow_eq_one,one_mul] at pair
    change S.Pair (A.obj 1) (F.obj (labels n 1).1 ⊗ H.obj (labels n 1).2) _
    simpa only [labels,map_one] using pair
  · intro i
    let j := labels n i
    have central := central_of_coprime F H u v odd.coprime_two_right
      (fun i => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
      (fun i => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    exact (Channels.phase_integral _).mp (tensor_integral R s (F.invertible u j.1) (H.invertible v j.2)
      (P.invertible p i) (central _ _) (m _) (q _))

#print axioms join_reads
end MonsterRoute.Canonical.Quartic
