import TensorRows
import LeechWindow

/-! The odd Leech comparison from two categorical axes. Only the
old placements, one low weight and neutral tests are specific to
the proposed mixed rows. No mixed products or squares are inputs. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module Seeds
open OppositeTensor
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def labels (n : ℕ) (i : ZMod (2*n)) : ZMod n × ZMod 2 :=
  (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i,ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i)

theorem step_label (n : ℕ) (i : ZMod (2*n)) : labels n 1 + labels n i = labels n (i+1) := by
  rw [add_comm i]
  exact Prod.ext (map_add _ _ _).symm (map_add _ _ _).symm

private theorem period (n : ℕ) (i : ZMod n) : n • i = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

variable {g h : Aut leechVOA} {n : ℕ} [NeZero n]
    {V : Type 1} [Category.{0} V] [MonoidalCategory V] [BraidedCategory V] [Balanced V]

def axes (odd : Odd n) (F : Phases V (ZMod n)) (H : Phases V (ZMod 2))
    (a : F.Onto) (b : H.Onto) :=
  Phases.join F H (Phases.central_of_coprime F H a b odd.coprime_two_right (period n) (period 2))

omit [NeZero n] in
theorem onto_axes (odd : Odd n) (F : Phases V (ZMod n)) (H : Phases V (ZMod 2))
    (a : F.Onto) (b : H.Onto) : (axes odd F H a b).Onto :=
  Phases.join_onto F a H b _

def Placed (g h : Aut leechVOA) (odd : Odd n) (bound : ℕ) : Prop :=
  ∃ (V : Type 1) (_c : Category.{0} V) (_m : MonoidalCategory V)
    (_b : BraidedCategory V) (_e : Balanced V)
    (R : Realization (fixedTheory (g*h)) V)
    (F : Phases V (ZMod n)) (H : Phases V (ZMod 2)) (a : F.Onto) (b : H.Onto)
    (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
    (T : Module.End ℂ A) (vac : A) (U : Set (FormalDist (End ℂ A)))
    (C : Stress U vac T) (D : Rows C (2*n)) (E : Old C (fixedTheory (g*h)))
    (B : Reading g h D E),
    let P := axes odd F H a b
    let o := onto_axes odd F H a b
    Nonempty (∀ i, Seeds.Embedding D E i (P.row o R (labels n i))) ∧
    (P.row o R (labels n 1)).isMod.weight 1 ≠ ⊥ ∧ B.data.Below bound

def TensorAt (g : Aut leechVOA) (odd : Odd n) : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) → ∀ b, Placed g h odd b

theorem odd_from_tensor (ord : orderOf g = n) (odd : Odd n) (large : 1 < n)
    (plus_test : PlusTest) (make : TensorAt g odd) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  have half : (g*h)^n = h := by
    rw [c.mul_pow,← ord,pow_orderOf_eq_one,one_mul,ord]
    obtain ⟨j,q⟩ := odd
    rw [q,pow_succ,pow_mul,pow_two,sq,one_pow,one_mul]
  have per : (g*h)^(2*n) = 1 := by
    rw [mul_comm,pow_mul,half,pow_two,sq]
  obtain ⟨b,_,window⟩ := leech_window per half neg
  obtain ⟨V,_,_,_,_,R,F,H,a,d,A,_,_,T,v,U,C,D,E,B,⟨j⟩,nz,test⟩ :=
    make h c oh neg (mixed_admissible cy quiet odd c oh neg) b
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have two : (1+1 : ZMod (2*n)) ≠ 0 := by
    intro q
    have t : ((2:ℕ):ZMod (2*n)) = 0 := by simpa [one_add_one_eq_two] using q
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp t)
    omega
  let K := (axes odd F H a d).adjacent (onto_axes odd F H a d) R (labels n) (step_label n) j
    (old_strong per).c2Cofinite two B.base.supplied x hx nx
  exact B.compare K ((window B ⟨K⟩).mpr test) (Or.inr plus_test) hy cy quiet odd c oh neg

theorem three_from_tensor (ord : orderOf g = 3) (plus_test : PlusTest)
    (make : TensorAt g (show Odd 3 from ⟨1,rfl⟩)) : Recognized g :=
  odd_from_tensor ord ⟨1,rfl⟩ (by decide) plus_test make

#print axioms odd_from_tensor
#print axioms three_from_tensor
end MonsterRoute.Canonical.Quartic
