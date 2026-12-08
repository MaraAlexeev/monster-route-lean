import IntegerAngles

/-! A certificate for a rejected spectrum either names jumps reaching
weight one or gives a signed power with negative quartic sum. Both
possibilities contradict a current-free move. The witness finder
is arbitrary and is not trusted. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

abbrev WitnessData := List ℕ ⊕ (ℕ × ℤ)
def energy (n : ℕ) (xs : List ℕ) : ℕ := (xs.map fun j => j*(n-j)).sum

def verifyLow (ds xs : List ℕ) (n a : ℕ) : WitnessData → Bool
  | .inl jumps => (a + jumps.sum == n) && jumps.all (fun t => xs.contains t)
  | .inr (k,z) => (z*z == 1) && decide (score ds k z < 0)

def checkEnergy (find : List ℕ → WitnessData) (ds : List ℕ) : Bool :=
  let n := common ds
  let xs := ds.flatMap (block n)
  let e := energy n xs
  let a := e / (4*n)
  e % (4*n) != 0 ||
    (n < a && a ≤ n+5 && a ≤ 2*n && n ≤ 78 && xs.contains 1) ||
    verifyLow ds xs n a (find ds)

theorem energy_eq {r : Axis → ℕ} (lt : ∀ i, r i < N) {a : ℕ} (b : Balance N a r)
    {xs : List ℕ} (eq : angles r = (xs : Multiset ℕ)) : energy N xs = 4*N*a := by
  have h := congrArg (fun l : Multiset ℕ => (l.map (fun j => j*(N-j))).sum) eq
  rw [angles,Multiset.map_map,Finset.sum_map_val,Multiset.map_coe,Multiset.sum_coe] at h
  rw [energy,← h]
  apply Nat.cast_injective (R := ℤ)
  simp only [Function.comp_apply,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (4:ℤ)*N*a = _ from b]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_sub (lt i).le]

theorem lift_jumps {r : Axis → ℕ} {xs : List ℕ} (eq : angles r = (xs : Multiset ℕ))
    (jumps : List ℕ) (h : ∀ t ∈ jumps, t ∈ xs) : ∃ l, List.map r l = jumps := by
  induction jumps with
  | nil => exact ⟨[],rfl⟩
  | cons t ts ih =>
    obtain ⟨l,rfl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have m : t ∈ angles r := eq.symm ▸ (show t ∈ (xs : Multiset ℕ) from h t List.mem_cons_self)
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨i::l,rfl⟩

theorem low_impossible (pn : 0 < N) {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N)
    {r : Axis → ℕ} (eq : angles r = pieces N ds) {a : ℕ} (v : AvoidsOne N a r)
    (ok : passes N r) (w : WitnessData) :
    verifyLow ds (ds.flatMap (block N)) N a w ≠ true := by
  rcases w with jumps|⟨k,z⟩
  · intro t
    simp [verifyLow] at t
    obtain ⟨hit,mem⟩ := t
    obtain ⟨l,rfl⟩ := lift_jumps (xs := ds.flatMap (block N)) eq jumps (fun t h => List.mem_flatMap.mpr (mem t h))
    exact v l hit
  intro h
  simp only [verifyLow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact (not_lt_of_ge (score_nonneg pn div eq ok k z h.1)) h.2

theorem checked_gap (pn : 0 < N) {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N)
    (per : common ds = N) {r : Axis → ℕ} (lt : ∀ i, r i < N)
    (eq : angles r = pieces N ds) {a : ℕ} (b : Balance N a r)
    (v : AvoidsOne N a r) (ok : passes N r) {find} (checked : checkEnergy find ds = true) :
    N < a ∧ a ≤ N+5 ∧ a ≤ 2*N ∧ N ≤ 78 ∧ ∃ i, r i = 1 := by
  have h := energy_eq lt b (xs := ds.flatMap (block N)) eq
  have p : 0 < 4*N := by omega
  have bad := low_impossible pn div eq v ok (find ds)
  simp [checkEnergy,per,h,Nat.mul_div_cancel_left _ p,bad] at checked
  obtain ⟨⟨⟨⟨lo,hi⟩,two⟩,cap⟩,one⟩ := checked
  refine ⟨lo,hi,two,cap,?_⟩
  have m : 1 ∈ angles r := by
    rw [eq]
    exact Multiset.mem_coe.mpr (List.mem_flatMap.mpr one)
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp m
  exact ⟨i,e⟩

#print axioms checked_gap
end MonsterRoute.Canonical.Quartic
