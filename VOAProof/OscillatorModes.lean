import OscillatorSpace

/-! The Heisenberg relations hold on the whole direct sum. The two
zero modes measure the actual charges, not just residue classes. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Module DirectSum
set_option maxHeartbeats 1800000
variable (E : ℤ × ℤ → Type) [∀ d, AddCommGroup (E d)] [∀ d, Module ℂ (E d)]

def level (n m : ℂ) (c : Bool) : ℂ := if c then 2*n*m else 2*n

def freq (i : Letter) : ℂ := (i.2:ℂ)+1

def positive (n m : ℂ) (i : Letter) : End ℂ (Ambient E) :=
  (freq i * level n m i.1) • down E i

def current (n m : ℂ) (c : Bool) : ℤ → End ℂ (Ambient E)
  | .ofNat 0 => diagonal E (charge m c)
  | .ofNat (j+1) => positive E n m (c,j)
  | .negSucc j => up E (c,j)

theorem mixed (n m : ℂ) (i j : Letter) (x : Ambient E) :
    positive E n m i (up E j x) - up E j (positive E n m i x) =
      if i = j then (freq i * level n m i.1) • x else 0 := by
  rw [positive,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,← smul_sub]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    congr 1
    apply DFinsupp.ext
    intro d
    change erase i (create i (x d)) - create i (erase i (x d)) = x d
    rw [same,add_sub_cancel_left]
  rw [ite_eq_right e]
  have h : down E i (up E j x) = up E j (down E i x) :=
    DFinsupp.ext fun _ => different e _
  rw [h,sub_self,smul_zero]

theorem pos_commute (n m : ℂ) (i j : Letter) (x : Ambient E) :
    positive E n m i (positive E n m j x) = positive E n m j (positive E n m i x) := by
  have h : down E i (down E j x) = down E j (down E i x) :=
    DFinsupp.ext fun _ => erases _ _ _
  simp only [positive,LinearMap.smul_apply,map_smul,h]
  exact smul_comm _ _ _

theorem zero_commute (n m : ℂ) (c b : Bool) (k : ℤ) (x : Ambient E) :
    current E n m c 0 (current E n m b k x) = current E n m b k (current E n m c 0 x) := by
  apply DFinsupp.ext
  intro d
  match k with
  | .ofNat 0 => exact smul_comm (charge m c d) (charge m b d) (x d)
  | .ofNat (l+1) =>
    change charge m c d • ((freq (b,l) * level n m b) • erase (b,l) (x d)) =
      (freq (b,l) * level n m b) • erase (b,l) (charge m c d • x d)
    rw [map_smul,smul_comm]
  | .negSucc l => exact (map_smul (create (b,l)) (charge m c d) (x d)).symm

theorem heisenberg (n m : ℂ) (c b : Bool) (p q : ℤ) (x : Ambient E) :
    current E n m c p (current E n m b q x) - current E n m b q (current E n m c p x) =
      if c = b ∧ p+q = 0 then ((p:ℂ)*level n m c) • x else 0 := by
  match p,q with
  | .ofNat 0,q => simp [zero_commute E n m c b q x]
  | .ofNat (k+1),.ofNat 0 => rw [show Int.ofNat 0 = 0 from rfl,zero_commute E n m b c  _,sub_self,ite_eq_right (by simp only [Int.ofNat_eq_natCast];omega)]
  | .negSucc k,.ofNat 0 => rw [show Int.ofNat 0 = 0 from rfl,zero_commute E n m b c _,sub_self,ite_eq_right (by simp only [Int.negSucc_eq];omega)]
  | .ofNat (k+1),.ofNat (l+1) =>
    rw [current,current,pos_commute,sub_self,ite_eq_right (by simp only [Int.ofNat_eq_natCast];omega)]
  | .negSucc k,.negSucc l =>
    rw [ite_eq_right (by simp only [Int.negSucc_eq];omega)]
    exact sub_eq_zero.mpr (DFinsupp.ext fun _ => creates (c,k) (b,l) _)
  | .ofNat (k+1),.negSucc l =>
    rw [current,current,mixed]
    have e : Int.ofNat (k+1) + Int.negSucc l = 0 ↔ k = l := by rw [Int.ofNat_eq_natCast,Int.negSucc_eq];omega
    simp only [e,Prod.mk.injEq]
    rw [Int.ofNat_eq_natCast,Int.cast_natCast]
    simp [freq]
  | .negSucc k,.ofNat (l+1) =>
    rw [current,current,← neg_sub,mixed]
    by_cases h : (b,l) = (c,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [ite_eq_left rfl,ite_eq_left ⟨rfl,by rw [Int.ofNat_eq_natCast,Int.negSucc_eq];omega⟩]
      rw [Int.negSucc_eq,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
      rw [neg_mul]
      exact (neg_smul (((l:ℂ)+1)*level n m b) x).symm
    rw [ite_eq_right h,neg_zero,ite_eq_right]
    rintro ⟨rfl,t⟩
    exact h (Prod.ext rfl (show l = k by rw [Int.ofNat_eq_natCast,Int.negSucc_eq] at t;omega))

#print axioms heisenberg
end MonsterRoute.Oscillators
end
