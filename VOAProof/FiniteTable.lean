import TableGraph
import FixedCofinite

/-! A finite comparison. Each row is the graph of a linear map on
a single finite-dimensional homogeneous space. No invertibility test
is needed. Only singular products of generators and the products at
index −2 used in the C₂ reduction have to match. -/
noncomputable section
namespace MonsterRoute.Tables
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)
local notation "m" => act V W
local notation "vac" => (V.vacuum,W.vacuum)

structure Cut (d : ℤ) : Prop where
  two : 2 ≤ d
  high : ∀ n > d, V.grading n ≤ O₂ V

theorem cut_exists (h : C2Cofinite V) : ∃ d, Cut V d := by
  obtain ⟨k,t⟩ := exists_grading_le_O₂ V h
  exact ⟨max 2 (k:ℤ),le_max_left _ _,fun n e => t n (by omega)⟩

structure Table (d : ℤ) where
  row : ℤ → Space
  outside : ∀ i, i < 0 ∨ 2*d ≤ i → row i = ⊥
  grade : ∀ i x, x ∈ row i → x.1 ∈ V.grading i ∧ x.2 ∈ W.grading i
  unique : ∀ i x y z, (x,y) ∈ row i → (x,z) ∈ row i → y = z
  cover : ∀ i, 0 ≤ i → i ≤ d → ∀ x ∈ V.grading i, ∃ y, (x,y) ∈ row i
  unit : vac ∈ row 0
  conformal : (V.conformalVector,W.conformalVector) ∈ row 2
  combine : ∀ i j, 0 ≤ i → 0 ≤ j → d < i+j+1 → i+j+1 < 2*d →
    ∀ x ∈ row i, ∀ y ∈ row j, m x (-2) y ∈ row (i+j+1)
  singular : ∀ i j, 0 ≤ i → i ≤ d → 0 ≤ j → j ≤ d →
    ∀ k, 0 ≤ k → k < i+j → ∀ x ∈ row i, ∀ y ∈ row j, m x k y ∈ row (i+j-k-1)

variable {V W} {d : ℤ}
namespace Table
variable (D : Table V W d)

def seeds (i : ℤ) : Set (A × B) := {x | 0 ≤ i ∧ i ≤ d ∧ x ∈ D.row i}

theorem valid : Seeds V W D.seeds where
  grade := fun i x h => D.grade _ _ h.2.2
  base := by
    rintro ⟨x,y⟩ ⟨_,_,h⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le (D.grade _ _ h).1)
    have eq := D.unique _ _ _ _ h ((D.row 0).smul_mem c D.unit)
    exact Submodule.mem_span_singleton.mpr ⟨c,Prod.ext rfl eq.symm⟩

local notation "R" => layer V W D.seeds

/-- At all weights we lift every state. In the table range the lift
agrees with the prescribed row. -/
def lifts (n : ℤ) : Submodule ℂ A :=
  ((R n) ⊓ (if n < 2*d then D.row n else ⊤)).map (LinearMap.fst ℂ A B)

theorem lift_iff (n : ℤ) (x : A) :
    x ∈ D.lifts n ↔ ∃ y, (x,y) ∈ R n ∧ (n < 2*d → (x,y) ∈ D.row n) := by
  constructor
  · rintro ⟨⟨u,v⟩,⟨a,b⟩,rfl⟩
    exact ⟨v,a,fun h => by rw [ite_eq_left h] at b; exact b⟩
  rintro ⟨y,a,b⟩
  refine ⟨(x,y),⟨a,?_⟩,rfl⟩
  split
  · exact b ‹_›
  trivial

theorem lift_all (c : Cut V d) (n : ℤ) : V.grading n ≤ D.lifts n := by
  suffices t : ∀ k : ℕ, ∀ i : ℤ, i < k → V.grading i ≤ D.lifts i from
    t n.toNat.succ n (by omega)
  intro k
  induction k with
  | zero =>
    intro i h
    rw [V.positivity i (by omega)]
    exact bot_le
  | succ k ih =>
    intro i lt x hx
    rcases lt_or_ge i 0 with neg|pos
    · rw [V.positivity i neg,Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    rcases le_or_gt i d with low|high
    · obtain ⟨y,h⟩ := D.cover i pos low x hx
      exact (D.lift_iff _ _).mpr ⟨y,Word.atom ⟨pos,low,h⟩,fun _ => h⟩
    have t := O₂_inf_grading_le_span_deg V i (show x ∈ O₂ V ⊓ V.grading i from
      ⟨c.high i high hx,hx⟩)
    refine Submodule.span_le.mpr ?_ t
    rintro _ ⟨p,q,a,b,ha,hb,e,rfl⟩
    rcases lt_or_ge p 0 with neg|np
    · rw [V.positivity _ neg,Submodule.mem_bot] at ha
      rw [ha,PreVertexAlgebra.smul_zero_left]; exact Submodule.zero_mem _
    rcases lt_or_ge q 0 with neg|nq
    · rw [V.positivity _ neg,Submodule.mem_bot] at hb
      rw [hb,PreVertexAlgebra.smul_zero_right]; exact Submodule.zero_mem _
    obtain ⟨u,hu,ru⟩ := (D.lift_iff p a).mp (ih p (by omega) ha)
    obtain ⟨v,hv,rv⟩ := (D.lift_iff q b).mp (ih q (by omega) hb)
    rw [show i = p+q+1 by omega]
    apply (D.lift_iff _ _).mpr
    refine ⟨W.smul u (-2) v,?_,fun small => D.combine p q np nq (by omega) small _ (ru (by omega)) _ (rv (by omega))⟩
    have h := D.valid.negative hu hv (-2) (by decide)
    rwa [show p+q- -2-1 = p+q+1 by ring] at h

include D in
theorem identify (c : Cut V d) (v : StronglyRational V) (w : StronglyRational W)
    (dim : ∀ i, finrank ℂ (V.grading i) = finrank ℂ (W.grading i)) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  apply D.valid.identify v w dim _ _ ⟨le_rfl,by have := c.two; omega,D.unit⟩
    ⟨by decide,c.two,D.conformal⟩
  · rintro i j x y k ⟨hi,li,hx⟩ ⟨hj,lj,hy⟩ pos
    rcases lt_or_ge k (i+j) with lt|ge
    · have h := D.singular i j hi li hj lj k pos lt x hx y hy
      obtain ⟨z,hz,rz⟩ := (D.lift_iff _ _).mp (D.lift_all c _ (D.grade _ _ h).1)
      have eq := D.unique _ _ _ _ (rz (by omega)) h
      rw [eq] at hz
      exact hz
    obtain ⟨a,b⟩ := D.grade _ _ hx
    obtain ⟨e,f⟩ := D.grade _ _ hy
    have r := V.smul_mem_grading a e k
    have t := W.smul_mem_grading b f k
    rw [V.positivity _ (by omega),Submodule.mem_bot] at r
    rw [W.positivity _ (by omega),Submodule.mem_bot] at t
    rw [act,r,t]; exact Submodule.zero_mem _
  intro i x hx
  obtain ⟨y,h,_⟩ := (D.lift_iff _ _).mp (D.lift_all c i hx)
  exact ⟨y,h⟩

end Table
#print axioms cut_exists
#print axioms Table.identify
end MonsterRoute.Tables
