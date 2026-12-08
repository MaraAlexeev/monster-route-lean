import FusionSquare
import LeechWindow
import SixRoute

/-! No coherent choice of intertwiners across increasing cutoffs is
needed. For fixed old rows one successful pair to each finite depth
gives a single pair satisfying the full square. The neutral test can
also be checked on the same finite target grades. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module Seeds
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {g h : Aut leechVOA}
    {A : Type} [AddCommGroup A] [Module ℂ A] {T : End ℂ A} {vac : A}
    {U : Set (FormalDist (End ℂ A))} {C : Stress U vac T}
    {D : Rows C 6} {E : Old C (fixedTheory (g*h))} {P : Pairing C}

structure Diagram (F : Six D E P) where
  read : Reading g h (n := 3) D E
  one : Seeds.Model D E 1
  two : Seeds.Model D E 2
  three : Seeds.Model D E 3

namespace Diagram
variable {F : Six D E P} (B : Diagram (g := g) (h := h) F)

def Depth (b : ℕ) : Prop :=
  B.read.data.Below b ∧ ∃ (y : Seeds.Model.First B.one B.two)
    (x : Seeds.Model.Second B.one B.two B.three) (ny : y ≠ 0) (nx : x ≠ 0),
    let I := Seeds.Model.arrows F B.one B.two B.three y x ny nx
    ∀ d : ℤ, 0 ≤ d → d < b → ∀ v ∈ C.grade d, Pairing.defect P (F.forward I) v = 0

theorem cutoff (per : (g*h)^6 = 1) (half : (g*h)^3 = h)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    ∃ b : ℕ, B.Depth b → B.read.data.Test ∧ ∃ I : Interior D E, F.Square I := by
  obtain ⟨c,_,t⟩ := leech_window (n := 3) per half neg
  obtain ⟨d,s⟩ := Seeds.Model.window F B.one B.two B.three (old_strong (n := 3) per).c2Cofinite
  refine ⟨max c d,?_⟩
  rintro ⟨low,y,x,ny,nx,h⟩
  let I := Seeds.Model.arrows F B.one B.two B.three y x ny nx
  have sq : F.Square I := (s y x ny nx).mpr (fun i p l => h i p (by omega))
  exact ⟨(t B.read ⟨F.adjacent I sq⟩).mpr (fun i p l => low i p (by omega)),I,sq⟩

#print axioms cutoff
end Diagram

def FusionAt (g : Aut leechVOA) : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) 6 →
    ∃ (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
      (T : End ℂ A) (vac : A) (U : Set (FormalDist (End ℂ A)))
      (C : Stress U vac T) (D : Rows C 6)
      (E : Old C (fixedTheory (g*h))) (P : Pairing C) (F : Six D E P)
      (B : Diagram (g := g) (h := h) F), ∀ b, B.Depth b

theorem three_from_fusion (ord : orderOf g = 3) (plus_test : PlusTest)
    (make : FusionAt g) : Recognized g := by
  apply three_from_two_arrows ord
  intro h c oh neg adm
  obtain ⟨A,_,_,T,v,U,C,D,E,P,F,B,t⟩ := make h c oh neg adm
  have half : (g*h)^3 = h := by
    rw [c.mul_pow,← ord,pow_orderOf_eq_one,one_mul,ord,show 3 = 2+1 from rfl,
      pow_succ,← oh,pow_orderOf_eq_one,one_mul]
  have per : (g*h)^6 = 1 := by
    rw [show 6 = 3*2 from rfl,pow_mul,half,← oh,pow_orderOf_eq_one]
  obtain ⟨b,k⟩ := B.cutoff per half neg
  obtain ⟨test,I,sq⟩ := k (t b)
  exact ⟨A,_,_,T,v,U,C,D,E,P,F,B.read,I,sq,test,Or.inr plus_test⟩

#print axioms three_from_fusion
end MonsterRoute.Canonical.Quartic
