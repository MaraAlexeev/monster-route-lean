import ReverseHalf
import MixedExchange

/-! Two routes for odd quiet turns. A mixed cyclic edge alone constructs
a full copy of Leech plus. Its reverse middle sector then gives Moonshine.
An ordinary reflection for the mixed edge can replace the reverse input. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Lifts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {Y Z : Obj} {g h : Aut leechVOA} {n : ℕ}
  {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}
  {z : Aut Z.V} {a : ℂ}

theorem transport_inversion (iso : Iso Z (pack leechVOA)) (quiet : Y.quiet)
    {v : Aut Z.V} (ord : orderOf v = 2) (i : ExtendsFixed v Y.V) :
    (∃ k : ExtendsFixed v VnatVOA, Cyclic 2 k) ∧ Nonempty (ExtendsFixed leechTheta Y.V) := by
  obtain ⟨f,bij⟩ := iso
  let p : Aut leechVOA := f.push bij v
  let r := f.inverse bij
  have inv (x) : f.f (r.f x) = x := (LinearEquiv.ofBijective f.f bij).apply_symm_apply _
  have eq (x) : v (r.f x) = r.f (p x) := f.inj (by rw [← f.push_apply bij,inv,inv]; rfl)
  have op : orderOf p = 2 := (f.push_order bij v).trans ord
  obtain ⟨u,hu⟩ := inversion_forced (i.comp (DoubleCover.restrict r eq)) op quiet
  let F := r.comp (asMap (X := pack leechVOA) u)
  have b : Function.Bijective F.f := (f.inverse_bijective bij).comp u.toLinearEquiv.bijective
  have t (x) : v (F.f x) = F.f (leechTheta x) := (eq _).trans (congrArg r.f (hu x))
  exact ⟨move_forward F b (fun x => (t x).symm) ord inversion_cyclic,
    ⟨i.comp (DoubleCover.restrict F t)⟩⟩

theorem plus_of_mixed (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (L : Labelled (X := pack leechVOA) (Z := Z) j (2*n) z a) :
    (∃ k : ExtendsFixed (z^n) VnatVOA, Cyclic 2 k) ∧ Nonempty (ExtendsFixed leechTheta Y.V) := by
  obtain ⟨iso,_,_,_,⟨I⟩⟩ := mixed_half hy hz cy quiet odd comm oh neg L
  exact transport_inversion iso quiet (half_period (Z := Z) (lt_trans zero_lt_one cy.1) L.ord) I.j

theorem return_recognizes (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (L : Labelled (X := pack leechVOA) (Z := Z) j (2*n) z a)
    (R : Returns (X := pack leechVOA) (Z := Z) (g := g) (h := h) j z n) :
    point Y = moonPoint := by
  obtain ⟨⟨k,ck⟩,_⟩ := plus_of_mixed hy hz cy quiet odd comm oh neg L
  have back := R.extract cy.1 odd comm (by rw [← cy.2.1,pow_orderOf_eq_one])
    (by rw [← oh,pow_orderOf_eq_one]) L
  exact same.mpr (reverse_identifies leech_good hy hz moon_good cy odd comm oh L back ck)

/-- This input only concerns the product turn on Leech. Neither the
quiet successor nor a comparison with Moonshine occurs in the input. -/
def ReversibleHalf (g h : Aut leechVOA) (n : ℕ) : Prop :=
  ∃ (Z : Obj) (_hz : Good Z) (j : ExtendsFixed (g*h) Z.V) (z : Aut Z.V) (a : ℂ),
    Labelled (X := pack leechVOA) (Z := Z) j (2*n) z a ∧
    Returns (X := pack leechVOA) (Z := Z) (g := g) (h := h) j z n

def ReflectedMove (t : Aut leechVOA) (N : ℕ) : Prop :=
  (∃ (Z : Obj) (_hz : Good Z) (j : ExtendsFixed t Z.V), Cyclic N j) ∧
    OrdinaryMirror (X := pack leechVOA) t N

theorem odd_recognizes (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (inv : ∀ x, image h x = -x)
    (build : ReversibleHalf g h n ∨ ReflectedMove (g*h) (2*n) ∨
      Crossing (X := pack leechVOA) g h (g*h) n 2) : point Y = moonPoint := by
  obtain ⟨i,ci⟩ := inversion_move oh inv
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x := fun _ hx =>
    order_two_negates i VnatVOA_grading_one (by rw [← pow_two,ph]) hx
  rcases build with ⟨Z,hz,j,z,a,L,R⟩ | other
  · exact return_recognizes hy hz cy quiet odd comm oh neg L R
  apply same.mpr
  apply crossing_identifies leech_good hy moon_good cy ci comm odd.coprime_two_right
  rcases other with ⟨⟨Z,hz,j,cj⟩,mirror⟩ | crossing
  · exact mirror_crossing leech_good hz cy.1 odd comm (by rw [← cy.2.1,pow_orderOf_eq_one]) ph cj mirror
  exact crossing

theorem odd_at_two (hy : Good Y) (cy : Cyclic (orderOf g) e) (quiet : Y.quiet)
    (odd : Odd (orderOf g))
    (build : ∀ h, Commute g h → orderOf h = 2 → (∀ x, image h x = -x) →
      ReversibleHalf g h (orderOf g) ∨ ReflectedMove (g*h) (2*orderOf g) ∨
      Crossing (X := pack leechVOA) g h (g*h) (orderOf g) 2)
    (s : Sample g (orderOf g)) : atTwo s := by
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  have m := odd_recognizes hy cy quiet odd c oh inv (build h c oh inv)
  apply (at_two_iff ⟨Y,hy,quiet,e,cy⟩ s).mp
  intro Z hz _ f cz
  exact (one_turn leech_good hz hy cz cy).trans m

#print axioms plus_of_mixed
#print axioms return_recognizes
#print axioms odd_at_two
end MonsterRoute.Canonical.Quartic
