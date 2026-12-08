import SeedStatic

/-! Order three recognition with two new arrows on the six mixed rows.
The circle test can be evaluated entirely on the old row actions. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def TwoArrowsAt (g : Aut leechVOA) : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) 6 →
    ∃ (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
      (T : End ℂ A) (vac : A) (U : Set (FormalDist (End ℂ A)))
      (C : Seeds.Stress U vac T) (D : Seeds.Rows C 6)
      (E : Seeds.Old C (fixedTheory (g*h))) (P : Seeds.Pairing C)
      (F : Seeds.Six D E P) (B : Reading g h (n := 3) D E)
      (I : Seeds.Interior D E) (s : F.Square I),
      B.data.Test ∧ ((B.placement (F.adjacent I s)).Back ∨ PlusTest)

theorem three_from_two_arrows {g : Aut leechVOA} (ord : orderOf g = 3)
    (make : TwoArrowsAt g) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  have odd : Odd 3 := ⟨1,rfl⟩
  obtain ⟨A,_,_,T,v,U,C,D,E,P,F,B,I,s,t,last⟩ :=
    make h c oh neg (mixed_admissible cy quiet odd c oh neg)
  exact B.compare (F.adjacent I s) t last hy cy quiet odd c oh neg

#print axioms three_from_two_arrows
end MonsterRoute.Canonical.Quartic
