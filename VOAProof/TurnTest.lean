import EnergyBounds
import TwistRaise
import SectorGap

/-! Necessary arithmetic conditions on the phases of an actual turn.
A list records repeated applications of creation operators. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def AvoidsOne (N a : ℕ) (r : Axis → ℕ) := ∀ l : List Axis, a + (l.map r).sum ≠ N

theorem raised_list (pos : 0 < N) (per : g^N = 1) (F : Frame V)
    (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i))
    {a : ℕ} (low : Bottom T ((a:ℂ)/N)) (live : T.weight ((a:ℂ)/N) ≠ ⊥)
    (l : List Axis) : T.weight (((a+(l.map r).sum:ℕ):ℂ)/N) ≠ ⊥ := by
  induction l with
  | nil => simpa using live
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,add_comm (r i),← add_assoc]
    exact raise T F pos per i (ph i).1 (ph i).2.2 low ih

theorem avoids (pos : 0 < N) (per : g^N = 1) (F : Frame V)
    (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i))
    {a : ℕ} (low : Bottom T ((a:ℂ)/N)) (live : T.weight ((a:ℂ)/N) ≠ ⊥)
    (empty : T.weight 1 = ⊥) : AvoidsOne N a r := by
  intro l eq
  have t := raised_list T pos per F r ph low live l
  rw [eq,div_self (show (N:ℂ) ≠ 0 by exact_mod_cast pos.ne')] at t
  exact t empty

theorem gap_of_unit {r : Axis → ℕ} {a : ℕ} (h : AvoidsOne N a r)
    (unit : ∃ i, r i = 1) : N < a := by
  obtain ⟨i,hi⟩ := unit
  by_contra! le
  apply h (List.replicate (N-a) i)
  simp [hi,le]

theorem generator_gap {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {e : ExtendsFixed g W} (cy : Cyclic N e) (quiet : W.grading 1 = ⊥)
    {i : ℕ} (hi : 0 < i) (lt : i < N) (cop : i.Coprime N) :
    ∃ (M : Type) (_add : AddCommGroup M) (_mod : @Module ℂ M _ _add.toAddCommMonoid)
      (R : TwistedModule (g^i) N M) (a : ℕ), 0 < a ∧ Bottom R ((a:ℂ)/N) ∧
      R.weight ((a:ℂ)/N) ≠ ⊥ ∧ R.weight 1 = ⊥ := by
  obtain ⟨hn,_,z,b,pr,ord,_,s⟩ := cy
  obtain ⟨M,ad,mo,R,p,_,⟨a,pa,occ,all⟩,inter,eig,inj,_,_,sel⟩ := s i hi lt
  have pos : 0 < N := by omega
  refine ⟨M,ad,mo,R,a,pa,?_,occ,no_massless pos (by rw [← ord,pow_orderOf_eq_one])
    (pow_ne_zero i (pr.ne_zero pos.ne')) (by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow])
    e R p inter eig inj sel cop quiet⟩
  intro v hv
  obtain ⟨d,rfl⟩ := all v hv
  rw [Complex.add_re,show (d:ℂ)/N = ((d:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
  exact le_add_of_nonneg_right (by positivity)

theorem turn_test {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {e : ExtendsFixed g W} (cy : Cyclic N e) (quiet : W.grading 1 = ⊥)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    (F : Frame V) (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i)) :
    ∃ a, 0 < a ∧ Balance N a r ∧ AvoidsOne N a r := by
  have h := generator_gap cy quiet (i := 1) (by decide) cy.1 (by simp)
  rw [pow_one] at h
  obtain ⟨M,ad,mo,R,a,pa,low,occ,empty⟩ := h
  have pos : 0 < N := lt_trans zero_lt_one cy.1
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  exact ⟨a,pa,balance R pos per F sr hol c r ph low occ,avoids R pos per F r ph low occ empty⟩

#print axioms avoids
#print axioms gap_of_unit
#print axioms generator_gap
#print axioms turn_test
end MonsterRoute.Fractional
