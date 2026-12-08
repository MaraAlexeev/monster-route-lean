import UnitGrid
import FrameCondition

/-! The allowed levels of the generator twist form one consecutive
sequence. In particular a comparison vector can always be taken in
weight two, even for a composite turn and an arbitrary model. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Fractional Products
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} {g : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

/-- One starting index works simultaneously for all lowest-weight models. -/
theorem consecutive (cy : Cyclic N e) (quiet : Y.quiet) :
    N ≤ 78 ∧ ∃ a : ℕ, N < a ∧ a ≤ N+5 ∧ a ≤ 2*N ∧
      ∀ s : Sample g N, s.w = (a:ℂ)/N ∧
        ∀ w, s.twist.weight w ≠ ⊥ ↔ ∃ k : ℕ, w = ((a+k:ℕ):ℂ)/N := by
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy quiet
  obtain ⟨lo,hi,two,cap,one⟩ := bounds cy quiet F r ph b
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  refine ⟨cap,a,lo,hi,two,fun s => unit_grid (lt_trans zero_lt_one cy.1) per
    F r ph b one s.twist s.low ?_⟩
  intro zero
  exact s.ne (zero.le s.mem)

/-- Every integer level from two onwards occurs in the generator sector. -/
theorem integral_levels (cy : Cyclic N e) (quiet : Y.quiet) (s : Sample g N)
    (d : ℕ) (hd : 2 ≤ d) : s.twist.weight (d:ℂ) ≠ ⊥ := by
  obtain ⟨_,a,_,_,two,all⟩ := consecutive cy quiet
  have le := two.trans (Nat.mul_le_mul_right N hd)
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one cy.1).ne'
  apply ((all s).2 _).mpr
  exact ⟨d*N-a,by rw [Nat.add_sub_of_le le,Nat.cast_mul,mul_div_cancel_right₀ _ nz]⟩

def atTwo (s : Sample g (orderOf g)) : Prop :=
  ∃ (x : s.carrier) (f : s.carrier →ₗ[ℂ] ℂ),
    x ∈ s.twist.weight ((2:ℤ):ℂ) ∧ f x = 1 ∧ readInMoon s.twist 2 x f

/-- Choose any convenient lowest-weight twist. Its weight-two comparison
is necessary and sufficient whenever a current-free successor exists. -/
theorem at_two_iff (h : realized g) (s : Sample g (orderOf g)) :
    Recognized g ↔ atTwo s := by
  constructor
  · obtain ⟨Y,hy,q,e,cy⟩ := h
    have live : s.twist.weight ((2:ℤ):ℂ) ≠ ⊥ := by
      simpa using integral_levels cy q s 2 le_rfl
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
    obtain ⟨f,norm⟩ := Module.Projective.exists_dual_eq_one ℂ nx
    intro recg
    exact ⟨x,f,hx,norm,(reading_iff s.twist hy (choose_twist q cy s) hx f norm).mpr
      (recg Y hy q e cy)⟩
  rintro ⟨x,f,hx,norm,r⟩ Y hy q e cy
  exact (reading_iff s.twist hy (choose_twist q cy s) hx f norm).mp r

/-- Exact remaining comparisons. Only realized Leech turns occur here.
The Moonshine side still ranges over arbitrary orders outside the sign class. -/
def GridComparisons : Prop :=
  (∀ g ∈ leechReps, 3 ≤ orderOf g → orderOf g ≤ 78 → FrameCondition g → realized g →
    ∃ s : Sample g (orderOf g), atTwo s) ∧ MoonIdentifications

theorem grid_iff : FurtherNeighbors ↔ GridComparisons := by
  rw [remaining_iff]
  constructor
  · rintro ⟨l,m⟩
    refine ⟨?_,m⟩
    intro g mem p _ _ h
    obtain ⟨Y,_,q,e,cy⟩ := id h
    have t := l g mem p (leech_spectrum cy q)
    obtain ⟨s,_⟩ := t h
    exact ⟨s,(at_two_iff h s).mp ((one_reading_iff g).mpr t)⟩
  rintro ⟨l,m⟩
  refine ⟨?_,m⟩
  intro g mem p _ h
  obtain ⟨Y,_,q,e,cy⟩ := id h
  obtain ⟨s,r⟩ := l g mem p (consecutive cy q).1 (frame_condition h) h
  exact (one_reading_iff g).mp ((at_two_iff h s).mpr r) h

theorem full_of_grid {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : GridComparisons) : Goal G := full_of_neighbors iso (grid_iff.mpr h)

#print axioms grid_iff
#print axioms full_of_grid
#check full_of_grid
#print axioms consecutive
#check consecutive
#print axioms integral_levels
#print axioms at_two_iff
#check at_two_iff
end MonsterRoute.Canonical.Quartic
