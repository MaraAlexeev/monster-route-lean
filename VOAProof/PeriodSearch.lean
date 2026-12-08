import SpectrumTree
import RadialFive

/-! Necessary tests on cyclotomic blocks of a fixed-point-free turn.
The odd moment is multiplied by 32 to keep the arithmetic integral. -/
namespace MonsterRoute.Canonical.Quartic.PeriodSearch

def twice (ds : List ℕ) (k j : ℕ) : ℤ :=
  if j = 5 then 2*powerSum ds (k*5) + 10*powerSum ds (k*3) + 20*powerSum ds k
  else doubled ds k 1 j

def oddScore (ds : List ℕ) (k : ℕ) : ℤ :=
  let t := twice ds k
  6*fifth t - 7200*numerator t 3 + 1048320*numerator t 1

def fails (ds : List ℕ) (k : ℕ) : Bool :=
  decide (score ds k 1 < 0) || decide (score ds k (-1) < 0)

def trials (ds : List ℕ) : List ℕ :=
  ds ++ [1,2,3,5,6,4,7,10,12,8,15,9,11,14,18,20,24,13,16,21,30,17,22,28,19,36,35,33,27,
    40,45,26,42,60,25,23,56,63,44,72,34,39]

def verify (ds : List ℕ) : Bool :=
  ds.contains (common ds) || (trials ds).any (fails ds) ||
    (!ds.contains 4 && decide (oddScore ds 1 + oddScore ds 2 ≠ 0))

def tree : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, left, ds => left == 0 && verify ds
  | fuel+1, lo, left, ds =>
    if left == 0 then verify ds
    else (choices lo left).all fun d => tree fuel d (left-width d) (ds ++ [d])

theorem tree_sound (fuel lo : ℕ) (pre rest : List ℕ)
    (sorted : rest.Pairwise (· ≤ ·)) (large : ∀ d ∈ rest, lo ≤ d ∧ 1 < d)
    (small : size rest ≤ 24) (time : size rest ≤ fuel)
    (h : tree fuel lo (size rest) pre = true) :
    verify (pre ++ rest) = true := by
  induction fuel generalizing lo pre rest with
  | zero =>
    cases rest with
    | nil => simpa [tree,size] using h
    | cons d ds =>
      have t := width_positive (large d List.mem_cons_self).2
      change width d + size ds ≤ 0 at time
      omega
  | succ fuel ih =>
    cases rest with
    | nil => simpa [tree,size] using h
    | cons d ds =>
      obtain ⟨bound,pos⟩ := large d List.mem_cons_self
      have eq : size (d::ds) = width d + size ds := rfl
      rw [eq] at small time h
      have t := width_positive pos
      have m : d ∈ pool := in_pool pos (by
        rw [← residues_size]
        change width d ≤ 24
        omega)
      have z : (width d + size ds == 0) = false := by simp; omega
      simp only [tree,z,Bool.false_eq_true,↓reduceIte] at h
      have v := List.all_eq_true.mp h d (by simp [choices,m,bound])
      rw [Nat.add_sub_cancel_left] at v
      obtain ⟨a,b⟩ := List.pairwise_cons.mp sorted
      simpa using ih d (pre ++ [d]) ds b
        (fun x hx => ⟨a x hx,(large x (List.mem_cons_of_mem _ hx)).2⟩)
        (by omega) (by omega) v

#print axioms tree_sound
end MonsterRoute.Canonical.Quartic.PeriodSearch
