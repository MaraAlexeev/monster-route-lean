import TwistReading

/-! Local recognition is equivalent to matching one normalized
matrix coefficient per realized generator twist. In every remaining
prime Leech case it is enough to choose the vector at weight two. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Module
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
  {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} (T : TwistedModule g n M)

theorem occupied (h : occurs T) : ∃ d : ℤ, T.weight (d:ℂ) ≠ ⊥ := by
  obtain ⟨_,_,_,_,_,_,⟨D⟩⟩ := h
  obtain ⟨x,_,ne⟩ := D.live
  by_contra! no
  have zero : integral T ≤ ⊥ := iSup_le (fun d => (no d).le)
  exact ne (zero (D.range.le (LinearMap.mem_range_self D.p x)))

def coefficientTest (g : Aut V) (allow : ℤ → Prop) : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g (orderOf g) M),
    eligibleFirst T → occurs T →
    ∃ d : ℤ, allow d ∧ ∃ (x : M) (f : M →ₗ[ℂ] ℂ),
      x ∈ T.weight (d:ℂ) ∧ f x = 1 ∧ readInMoon T d x f

theorem coefficient_iff (g : Aut V) (allow : ℤ → Prop)
    (level : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g (orderOf g) M),
      eligibleFirst T → occurs T → ∃ d : ℤ, allow d ∧ T.weight (d:ℂ) ≠ ⊥) :
    Recognized g ↔ coefficientTest g allow := by
  constructor
  · intro recg M _ _ R el occ
    obtain ⟨d,ok,ne⟩ := level R el occ
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨f,norm⟩ := Module.Projective.exists_dual_eq_one ℂ nx
    obtain ⟨Y,hy,q,⟨e,cy⟩,use⟩ := occ
    exact ⟨d,ok,x,f,hx,norm,(reading_iff R hy use hx f norm).mpr (recg Y hy q e cy)⟩
  intro test Y hy q e cy
  obtain ⟨M,ad,mo,R,el,use⟩ := first_present (Y := Y) cy
  obtain ⟨_,_,_,f,hx,norm,matchR⟩ := test R el ⟨Y,hy,q,⟨e,cy⟩,use⟩
  exact (reading_iff R hy use hx f norm).mp matchR

theorem leech_coefficient (g : Aut leechVOA) :
    Recognized g ↔ coefficientTest g (fun d => (orderOf g).Prime → d = 2) := by
  apply coefficient_iff
  intro M _ _ R el occ
  by_cases hp : (orderOf g).Prime
  · obtain ⟨Y,_,q,⟨e,_⟩,_⟩ := occ
    have free : Fractional.FreeCurrents g := by
      intro x hx fix
      by_contra ne
      exact fixed_survives e hx ne fix q
    exact ⟨2,fun _ => rfl,by simpa using prime_two hp (pow_orderOf_eq_one g) free R el⟩
  obtain ⟨d,h⟩ := occupied R occ
  exact ⟨d,fun p => (hp p).elim,h⟩

def ReadingCases : Prop :=
  (∀ g : Aut leechVOA, g ∈ leechReps → 3 ≤ orderOf g → SpectrumTest g (orderOf g) →
    coefficientTest g (fun d => (orderOf g).Prime → d = 2)) ∧
  (∀ g : Aut VnatVOA, 2 ≤ orderOf g → coefficientTest g (fun _ => True))

theorem reading_reduction : FurtherNeighbors ↔ ReadingCases := by
  have moon (g : Aut VnatVOA) : Recognized g ↔ coefficientTest g (fun _ => True) := by
    apply coefficient_iff
    intro M _ _ R _ occ
    obtain ⟨d,h⟩ := occupied R occ
    exact ⟨d,trivial,h⟩
  rw [spectrum_reduction]
  exact and_congr (forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => leech_coefficient g) (forall_congr' fun g => forall_congr' fun _ => moon g)

theorem full_of_readings {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : ReadingCases) : Goal G := full_of_neighbors iso (reading_reduction.mpr h)

#print axioms leech_coefficient
#print axioms reading_reduction
#print axioms full_of_readings
#check full_of_readings
end MonsterRoute.Canonical
