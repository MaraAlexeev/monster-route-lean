import CharacterTest
import EnergyCases

/-! Recognize the presence of any state at weight one in a twist
from the original algebra. This includes excited states. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

def reads_current (g : Aut V) (N : ℕ) : Prop :=
  ∃ h, energy_test g N h ∧ ∃ (m : ℕ) (a : ℂ),
    h + (m:ℂ)/N = 1 ∧ a ≠ 0 ∧ level_test g N m a

theorem positive_reading (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (m : ℕ) :
    (∃ a, a ≠ 0 ∧ level_test g N m a) ↔ piece s m ≠ ⊥ := by
  simp_rw [level_iff s pos per sr hol]
  rw [occupied_iff,vacuum_level]
  constructor
  · rintro ⟨_,h,rfl⟩ e
    exact h (by rw [relative_size,e,zero_div])
  intro h
  exact ⟨_,div_ne_zero h s.size_ne,rfl⟩

theorem current_sound (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (h : reads_current g N) :
    s.twist.weight 1 ≠ ⊥ := by
  obtain ⟨_,test,m,a,e,ne,t⟩ := h
  rw [correct s per test] at e
  have nz := (positive_reading s pos per sr hol m).mp ⟨a,ne,t⟩
  have w : level s m = 1 := by simpa [level] using e
  rwa [← w]

theorem current_complete (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V)
    (all : ∀ w, s.twist.weight w ≠ ⊥ → ∃ m : ℕ, w = s.w + (m:ℂ)/N)
    (ne : s.twist.weight 1 ≠ ⊥) : reads_current g N := by
  obtain ⟨m,e⟩ := all 1 ne
  have w : level s m = 1 := by simpa [level] using e.symm
  obtain ⟨a,nz,t⟩ := (positive_reading s pos per sr hol m).mpr
    (show s.twist.weight (level s m) ≠ ⊥ by rwa [w])
  exact ⟨s.w,complete s pos per sr hol,m,a,e.symm,nz,t⟩

theorem current_survives (h : Good X) {a : Aut X.V} {e : ExtendsFixed a Y.V}
    (cy : Cyclic N e) (test : reads_current a N) : ¬ Y.quiet := by
  obtain ⟨s,z,b,⟨D⟩⟩ := first_sample (Y := Y) cy
  have per : a^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (current_sound s (by have := cy.1; omega) per h.2.1 h.2.2 test)
  obtain ⟨y,_,hy,ey⟩ := lift_level s.twist (Y := Y) D (d := 1) (x := x) (by simpa using hx)
  intro q
  rw [show Y.V.grading 1 = ⊥ from q,Submodule.mem_bot] at hy
  exact nz (ey.symm.trans (by rw [hy,map_zero]))

#print axioms current_survives
end MonsterRoute.Canonical
