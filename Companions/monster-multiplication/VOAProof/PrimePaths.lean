import InversionUnique

/-! Subdivision is used only after the minimum problem. It preserves
the product of the edge orders, and produces actual paths on points. -/
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

private theorem join {x y z : Point} {a b : List ℕ}
    (s : Path x a y) (t : Path y b z) : Path x (a ++ b) z := by
  induction s with
  | nil => exact t
  | cons e _ ih => exact .cons e (ih t)

/-- The same prime subdivision can be followed in both directions. -/
def Chain (x : Point) (n : ℕ) (y : Point) : Prop :=
  ∃ l : List ℕ, l.prod = n ∧ (∀ p ∈ l, Nat.Prime p) ∧ Path x l y ∧ Path y l.reverse x

theorem empty {x : Point} (hx : Member x) : Chain x 1 x :=
  ⟨[],rfl,by simp,.nil hx,.nil hx⟩

theorem Chain.join {x y z : Point} {m n : ℕ} (s : Chain x m y) (t : Chain y n z) :
    Chain x (m*n) z := by
  obtain ⟨a,rfl,p,u,v⟩ := s
  obtain ⟨b,rfl,q,g,h⟩ := t
  refine ⟨a++b,List.prod_append,?_,Subdivision.join u g,?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (p r) (q r)
  · rw [List.reverse_append]
    exact Subdivision.join h v

theorem single {x y : Point} {p : ℕ} (hp : p.Prime)
    (s : Edge x p y) (t : Edge y p x) : Chain x p y :=
  ⟨[p],mul_one _,by simpa using hp,.cons s (.nil s.members.2),.cons t (.nil t.members.2)⟩

/-- E is indexed by divisors, so no compatibility between independent
choices of prime generators is needed. -/
theorem divisors {n : ℕ} (pn : 0 < n) (E : ℕ → Point) (one : Member (E 1))
    (step : ∀ d e p, d ∣ n → e*p = d → Nat.Prime p →
      Edge (E d) p (E e) ∧ Edge (E e) p (E d)) :
    Chain (E n) n (E 1) := by
  suffices ∀ d, d ∣ n → Chain (E d) d (E 1) from this n (dvd_refl _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases eq : d = 1
    · subst d
      exact empty one
    have pos := Nat.pos_of_dvd_of_pos hd pn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd eq
    have a := Nat.div_mul_cancel hpd
    obtain ⟨s,t⟩ := step _ _ _ hd a hp
    have b := ih (d/p) (Nat.div_lt_self pos hp.one_lt) ((Nat.div_dvd_of_dvd hpd).trans hd)
    have c := (single hp s t).join b
    rwa [mul_comm p,a] at c

def Refines24 : Prop :=
  ∀ {x y n}, At24 x → Edge x n y → Chain x n y

theorem path (r : Refines24) {x y a} (c : At24 x) (s : Path x a y) : Chain x a.prod y := by
  induction s with
  | nil h => exact empty h
  | cons e _ ih => exact (r c e).join (ih (e.stays c))

/-- It suffices to prove the prime quiet assertion just at Moonshine. -/
def QuietPrime : Prop :=
  ∀ {p y}, Nat.Prime p → Edge moonPoint p y → Quiet y → y = moonPoint

def LeechPrime : Prop :=
  ∀ {p y}, Nat.Prime p → p ≠ 2 → Edge leechPoint p y → Quiet y → y = moonPoint

theorem along_primes (l : LeechPrime) (m : QuietPrime) {x y a}
    (s : Path x a y) (pr : ∀ p ∈ a, Nat.Prime p)
    (c : At24 x) (start : Quiet x → x = moonPoint) : Quiet y → y = moonPoint := by
  induction s with
  | nil => exact start
  | @cons x y z p ps e _ ih =>
    have hp := pr p (by simp)
    apply ih (fun k h => pr k (List.mem_cons_of_mem _ h)) (e.stays c)
    intro q
    rcases before_quiet e c q with t | t
    · subst x
      by_cases h : p = 2
      · subst p
        exact inversion_unique_neighbor e q
      exact l hp h e q
    · rw [start t] at e
      exact m hp e q

theorem neighbors (r : Refines24) (l : LeechPrime) (m : QuietPrime) : FurtherNeighbors := by
  constructor
  · intro n y _ e
    have c : At24 leechPoint := by
      intro X eq nz
      exact ((same.mp eq.symm).charge nz).symm.trans leechVOA_centralCharge
    obtain ⟨a,_,pr,s,_⟩ := r c e
    exact along_primes l m s pr c (fun q => (not_quiet_leech q).elim)
  · intro n y e
    have c : At24 moonPoint := by
      intro X eq nz
      exact ((same.mp eq.symm).charge nz).symm.trans moon_charge
    obtain ⟨a,_,pr,s,_⟩ := r c e
    exact along_primes l m s pr c (fun _ => rfl)

theorem goal {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (r : Refines24) (l : LeechPrime) (m : QuietPrime) : Goal G :=
  full_of_neighbors iso (neighbors r l m)

#print axioms divisors
#print axioms path
#print axioms neighbors
#print axioms goal
end MonsterRoute.Canonical.Subdivision
