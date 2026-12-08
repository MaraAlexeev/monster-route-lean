import PlusTest
import ReverseRoute
import MixedAdmissible

/-! Replace the reverse half by one fixed calculation in Leech plus.
The forward edge alone supplies the actual fixed copy, including its
full range and the involution on the quiet successor. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Lifts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {Y Z : Obj} {g h : Aut leechVOA} {n : ℕ}
  {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

theorem plus_fixed_copy (iso : Iso Z (pack leechVOA)) (quiet : Y.quiet)
    {v : Aut Z.V} (ord : orderOf v = 2) {w : Aut Y.V}
    (I : FixedCopy (fixedTheory v) w) : Nonempty (FixedCopy leechVOAPlus w) := by
  obtain ⟨f,bij⟩ := iso
  let p : Aut leechVOA := f.push bij v
  let r := f.inverse bij
  have inv (x) : f.f (r.f x) = x := (LinearEquiv.ofBijective f.f bij).apply_symm_apply _
  have eq (x) : v (r.f x) = r.f (p x) := f.inj (by rw [← f.push_apply bij,inv,inv]; rfl)
  have op : orderOf p = 2 := (f.push_order bij v).trans ord
  obtain ⟨u,hu⟩ := inversion_forced (I.j.comp (DoubleCover.restrict r eq)) op quiet
  let F := r.comp (asMap (X := pack leechVOA) u)
  have b : Function.Bijective F.f := (f.inverse_bijective bij).comp u.toLinearEquiv.bijective
  have t (x) : v (F.f x) = F.f (leechTheta x) := (eq _).trans (congrArg r.f (hu x))
  let K := DoubleCover.restrict F t
  refine ⟨⟨I.j.comp K,fun x => ?_⟩⟩
  rw [I.range]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := DoubleCover.restrict_surj F t b y
    exact ⟨z,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨K.f y,rfl⟩

theorem plus_of_forward (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (cj : Cyclic (2*n) j) :
    ∃ w : Aut Y.V, orderOf w = 2 ∧ Nonempty (FixedCopy leechVOAPlus w) := by
  obtain ⟨z,a,L⟩ := label_edge (X := pack leechVOA) (Z := Z) cj
  obtain ⟨iso,_,w,ow,⟨I⟩⟩ := mixed_half hy hz cy quiet odd comm oh neg L
  have pn := lt_trans zero_lt_one cy.1
  exact ⟨w^n,half_period (Z := Y) pn (by rwa [mul_comm]),
    plus_fixed_copy iso quiet (half_period (Z := Z) pn L.ord) I⟩

theorem forward_recognizes (test : PlusTest)
    (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (cj : Cyclic (2*n) j) :
    point Y = moonPoint := by
  obtain ⟨w,ow,⟨I⟩⟩ := plus_of_forward hy hz cy quiet odd comm oh neg cj
  exact plus_identifies test hy quiet I (by rw [← ow,pow_orderOf_eq_one])

theorem forward_odd (test : PlusTest)
    (build : ∀ (t : Aut leechVOA) N, AdmissibleTurn (pack leechVOA) t N →
      ∃ (Z : Obj) (_hz : Good Z) (j : ExtendsFixed t Z.V), Cyclic N j)
    (odd : Odd (orderOf g)) : Recognized g := by
  intro Y hy quiet e cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x := fun _ hx =>
    order_two_negates i VnatVOA_grading_one sq hx
  obtain ⟨Z,hz,j,cj⟩ := build _ _ (mixed_admissible cy quiet odd c oh neg)
  exact forward_recognizes test hy hz cy quiet odd c oh neg cj

#print axioms plus_of_forward
#print axioms forward_odd
end MonsterRoute.Canonical.Quartic
