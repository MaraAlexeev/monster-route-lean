import MoveCoordinates

/-! Reindexing the twists by multiplication by a unit modulo the order.
For a non-generator sector the lift must change too. Its fixed vectors
are unchanged because a power of the new lift gives the old one back. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}
  {n k i j : ℕ}

theorem undo_unit {D : Type*} [Monoid D] {u : D} (pn : 1 < n)
    (unit : k.Coprime n) (per : u^n = 1) : ∃ b : ℕ, (u^k)^b = u := by
  obtain ⟨b,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime unit pn
  exact ⟨b,by rw [← pow_mul,pow_eq_pow_mod (k*b) per,eq,pow_one]⟩

theorem unit_index (pn : 1 < n) (unit : k.Coprime n) (hi : 0 < i) (lt : i < n) :
    0 < k*i % n ∧ k*i % n < n ∧ ((k*i % n).Coprime n ↔ i.Coprime n) := by
  refine ⟨Nat.pos_of_ne_zero (fun z => ?_),Nat.mod_lt _ (by omega),?_⟩
  · have div := unit.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero z)
    exact (not_le_of_gt lt) (Nat.le_of_dvd hi div)
  have h : (k*i % n).Coprime n ↔ (k*i).Coprime n := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec n (k*i),Nat.gcd_comm]
  rw [h,Nat.coprime_mul_iff_left,and_iff_right unit]

theorem aut_fixed_power {x} (h : g x = x) (b : ℕ) : (g^b) x = x := by
  induction b with
  | zero => rw [pow_zero]; rfl
  | succ b ih => rw [pow_succ',Aut.mul_apply,ih,h]

theorem end_fixed_power {x : B} {r : Module.End ℂ B} (h : r x = x)
    (b : ℕ) : (r^b) x = x := by
  induction b with
  | zero => rw [pow_zero]; rfl
  | succ b ih => rw [pow_succ',Module.End.mul_apply,ih,h]

theorem transport_twist {u v : Aut V} (eq : u = v) (T : TwistedModule u n B) :
    (eq ▸ T : TwistedModule v n B).weight = T.weight ∧
      (eq ▸ T : TwistedModule v n B).YM = T.YM := by cases eq; exact ⟨rfl,rfl⟩

theorem selected_power (pn : 1 < n) (unit : k.Coprime n)
    (idx : j = k*i % n) (cop : j.Coprime n ↔ i.Coprime n)
    (eq : g^j = (g^k)^i)
    (T : TwistedModule (g^j) n B) (S : Submodule ℂ B)
    (h : Selected g T S) : Selected (g^k) (eq ▸ T) S := by
  unfold Selected
  obtain ⟨weights,fields⟩ := transport_twist eq T
  refine ⟨fun pos => ?_,fun neg => ?_⟩
  · rw [weights]; exact h.1 (cop.mpr pos)
  obtain ⟨r,per,act,rot,fix⟩ := h.2 (mt cop.mp neg)
  have powers (a : ℕ) (u l x) :
      (r^a) (T.YM u l x) = T.YM ((g^a) u) l ((r^a) x) := by
    induction a with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ a ih => rw [pow_succ',pow_succ',Module.End.mul_apply,ih,act,Aut.mul_apply]; rfl
  refine ⟨r^k,by rw [← pow_mul,Nat.mul_comm,pow_mul,per,one_pow],?_,?_,?_⟩
  · rw [fields]
    exact powers k
  · rw [weights,← pow_mul,pow_eq_pow_mod (k*i) per,← idx]
    exact rot
  intro x
  rw [fix]
  obtain ⟨b,hb⟩ := undo_unit pn unit per
  exact ⟨fun hx => end_fixed_power hx _,fun hx => hb ▸ end_fixed_power hx b⟩
#print axioms selected_power
end MonsterRoute.Canonical
