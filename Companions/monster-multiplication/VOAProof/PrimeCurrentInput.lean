import PrimeSpectrum

/-! Use the current theorem on the same table as the reflection.
The two axes are quiet because their conformal extensions are quiet.
No assertion about the lowest weight of arbitrary samples is needed. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

theorem Copy.no_current {S : AddSubgroup (Label n)} (A : Copy U X L S)
    (q : X.quiet) {x : Label n} (h : x ∈ S) : (L x).isMod.weight 1 = ⊥ := by
  apply bot_unique
  intro v m
  let i : S := ⟨x,h⟩
  have t : A.put i v ∈ (adjointModule X.V).weight 1 := by
    apply eigenvector_mem_weight
    have a := A.act i U.V.conformalVector 1 v
    rw [A.j.conformal,(L x).isMod.L0_weight _ _ m,map_smul] at a
    exact a.symm
  have eq : adjWeight X.V 1 = X.V.grading 1 := by simpa using adjWeight_cast X.V 1
  change A.put i v ∈ adjWeight X.V 1 at t
  rw [eq,show X.V.grading 1 = ⊥ from q,Submodule.mem_bot] at t
  exact A.injective i (t.trans (map_zero _).symm)

/-- Instantiate D by the shared split data including the prime
spectrum and normalized modular inversion when the order is prime. -/
def Current (D : Data) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (U : Obj) (L : Label p → LWModule U.V),
    D p U L → C2Cofinite U.V → U.V.centralCharge = 24 →
      (∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥) →
      (L (1,-1)).isMod.weight (1-1/(p:ℂ)) ≠ ⊥

def FixedCofinite : Prop :=
  ∀ (X : Obj), Good X → ∀ (g : Aut X.V) (p : ℕ), p.Prime → orderOf g = p → C2Cofinite (fixedTheory g)

variable {D : Data}

theorem quiet_from_current (st : SplitTheory (WithClasses D)) (mirror : Reflection D)
    (current : Current D) (finite : FixedCofinite) : QuietPrime := by
  intro p y hp edge q
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨Y,hy,rfl,g,e,cy⟩ := concrete_source (X := pack VnatVOA) edge
  have adm := admissible moon_good cy
  obtain ⟨L,⟨A⟩,_,rows,d,_⟩ := st _ _ _ moon_good adm
  let B := A.atD 1 (one_dvd p)
  have last : point B.X = point Y := one_turn moon_good B.good hy (axis_cyclic B.copy adm rows) cy
  have axes (a j : ZMod p) (h : a = 0 ∨ j = 0) : (L (a,j)).isMod.weight 1 = ⊥ := by
    rcases h with h|h
    · exact A.src.no_current VnatVOA_grading_one (source.mpr h)
    · exact B.copy.no_current (quiet_iff.mp (last.symm ▸ q)) (target.mpr h)
  have charge := ((forgetFixed g).charge moon_good.1).symm.trans moon_charge
  have wt := current p (pack (fixedTheory g)) L d (finite _ moon_good g p hp cy.2.1) charge axes
  have base : (pack (fixedTheory g)).quiet := by
    apply bot_unique
    intro x hx
    have t := e.grade 1 hx
    rw [show Y.V.grading 1 = ⊥ from quiet_iff.mp q,Submodule.mem_bot,← map_zero e.f] at t
    exact e.inj t
  have m := mirror p (pack (fixedTheory g)) L hp.one_lt d base ⟨-1,wt⟩
  have old := A.mirror_points p (dvd_refl p) hp.one_lt source_sum m
  exact last.symm.trans ((A.same_index _ _ (Nat.div_self hp.pos).symm).trans
    (old.symm.trans (A.source_point moon_good hp.one_lt)))

theorem current_goal {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (spec : PrimeSpectrum) (st : SplitTheory (WithClasses D))
    (mirror : Reflection D) (current : Current D) (finite : FixedCofinite) : Goal G := by
  have pt := prime_theory spec st
  exact goal iso (refines pt st)
    (leech_prime pt st (fun n _ U L h d => mirror n U L h d.1))
    (quiet_from_current st mirror current finite)

#print axioms Copy.no_current
#print axioms quiet_from_current
#print axioms current_goal
end MonsterRoute.Canonical.Subdivision
