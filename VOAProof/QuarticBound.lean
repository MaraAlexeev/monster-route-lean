import QuarticShell

/-! The missing inner products ±3 give a nonnegative quartic on
the shortest shell. Hence the displayed trace combination of any
integral Leech isometry is a nonnegative integer. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "J" => Fin (rank leech)

def testPoly {R : Type} [CommRing R] (x : R) := x*(x-1)*(x-2)*(x-4)

theorem allowed (S : System leech) (i : S.I) (y : leech.carrier)
    (hy : leech.form y y = 4) : 0 ≤ testPoly (leech.form (S.v i) y) := by
  obtain ⟨j,rfl|rfl⟩ := S.covers y hy
  · by_cases h : i = j
    · subst j; norm_num [S.norm,testPoly]
    obtain ⟨a,b⟩ := S.bounds h
    generalize leech.form (S.v i) (S.v j) = n at *
    interval_cases n <;> norm_num [testPoly]
  rw [map_neg]
  by_cases h : i = j
  · subst j; norm_num [S.norm,testPoly]
  obtain ⟨a,b⟩ := S.bounds h
  generalize leech.form (S.v i) (S.v j) = n at *
  interval_cases n <;> norm_num [testPoly]

def symmPart (M : Matrix J J ℂ) : Matrix J J ℂ := fun i j => (M i j + M j i)/2

theorem symmetric (M : Matrix J J ℂ) : (symmPart M)ᵀ = symmPart M := by
  ext i j
  exact congrArg (fun x : ℂ => x/2) (add_comm _ _)

theorem val_symm (M : Matrix J J ℂ) (x : J → ℂ) :
    val (symmPart M) x = ∑ i, x i * (M *ᵥ x) i := by
  let f (i j : J) := x i * (M i j * x j)
  have t : ∑ i, ∑ j, (symmPart M i j * x i * x j) =
      ((∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i)/2 := by
    simp only [← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      unfold symmPart f
      ring
  rw [val,t,show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,f]
  ring

def matrixOf (b : leech.carrier →ₗ[ℤ] leech.carrier) := oscMatrix leech leech b

theorem value_on_line (S : System leech) (b : leech.carrier →ₗ[ℤ] leech.carrier) (i : S.I) :
    sample S (symmPart (matrixOf b)) i = (leech.form (S.v i) (b (S.v i)) : ℂ) := by
  rw [sample,val_symm,matrixOf,oscMatrix_chargeCoord leech leech leech_posDef,
    sum_chargeCoord leech leech_posDef]

def obstruction (M : Matrix J J ℂ) :=
  let t := numerator (traces (symmPart M))
  48*t 4 - 2520*t 3 + 35280*t 2 - 131040*t 1

theorem quartic_bound (b : leech.carrier →ₗ[ℤ] leech.carrier)
    (iso : ∀ x, leech.form (b x) (b x) = leech.form x x) :
    ∃ z : ℤ, 0 ≤ z ∧ obstruction (matrixOf b) = (z : ℂ) := by
  obtain ⟨S⟩ := leech_lines_exist
  refine ⟨∑ i, testPoly (leech.form (S.v i) (b (S.v i))),
    Finset.sum_nonneg (fun i _ => allowed S i _ ((iso _).trans (S.norm i))),?_⟩
  obtain ⟨a,c,d,e⟩ := shell_moments S _ (symmetric (matrixOf b))
  have poly (x : ℤ) : ((testPoly x : ℤ) : ℂ) =
      (x:ℂ)^4 - 7*(x:ℂ)^3 + 14*(x:ℂ)^2 - 8*(x:ℂ)^1 := by
    unfold testPoly
    push_cast
    ring
  rw [Int.cast_sum]
  simp only [poly,← value_on_line S b,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,a,c,d,e]
  unfold obstruction
  ring

#print axioms quartic_bound
#check quartic_bound
end MonsterRoute.Canonical.Quartic
