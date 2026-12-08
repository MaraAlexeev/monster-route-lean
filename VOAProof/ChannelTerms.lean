import VOA.Modularity.Twisted

/-! Three channels at a given total mode numerator. The iterate
uses the actual product of the acting vertex algebra. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.VertexOperatorAlgebra Module
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (N : ℕ) (u v : A) (x : M) (f : M →ₗ[ℂ] ℂ)

def Truncated := ∀ a y, ∃ K : ℤ, ∀ n, K ≤ n → Y a n y = 0

def outer (k t n : ℤ) := f (Y u (k-(n+1)*N) (Y v (t-k+(n+1)*N) x))
def inner (k t n : ℤ) := f (Y v (t-k+(n+1)*N) (Y u (k-(n+1)*N) x))
def iterated (t n : ℤ) := f (Y (V.smul u (-1-n) v) (t+(n+1)*N) x)

theorem bounds (pos : 0 < N) (cut : Truncated Y) (k t : ℤ) :
    (∃ a, ∀ n, a < n → outer Y N u v x f k t n = 0) ∧
    (∃ b, ∀ n, n < b → inner Y N u v x f k t n = 0) ∧
    (∃ c, ∀ n, n < c → iterated V Y N u v x f t n = 0) := by
  obtain ⟨i,a⟩ := cut u x
  obtain ⟨j,b⟩ := cut v x
  obtain ⟨m,c⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  refine ⟨⟨max 0 (j+k-t),?_⟩,⟨min (-1) (k-i-1),?_⟩,⟨-m,?_⟩⟩
  · intro n hn
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ N by omega) (show 0 ≤ n+1 by omega)
    rw [outer,b _ (by linarith [le_max_right (0:ℤ) (j+k-t)]),map_zero,map_zero]
  · intro n hn
    have := mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ N by omega) (show n+1 ≤ 0 by omega)
    rw [inner,a _ (by linarith [min_le_right (-1:ℤ) (k-i-1)]),map_zero,map_zero]
  · intro n hn
    simp [iterated,c (-1-n) (by omega)]

def direct (l k m i : ℤ) := (negOnePow i * cbz l i) • Y u (l*N+k-i*N) (Y v (m+i*N) x)
def back (l k m : ℤ) (i : ℕ) :=
  cbinom ((k:ℂ)/N) i • Y (V.smul u (l+i) v) (k+m-i*N) x

theorem direct_fin (pos : 0 < N) (cut : Truncated Y) (l k m : ℤ) :
    Function.HasFiniteSupport (direct Y N u v x l k m) := by
  obtain ⟨a,h⟩ := cut v x
  refine (Set.finite_Icc (0:ℤ) (a-m)).subset ?_
  intro i hi
  by_contra e
  apply hi
  unfold direct
  rcases lt_or_ge i 0 with n|n
  · rw [cbz_apply_neg _ n,mul_zero,zero_smul]
  · have t := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ N by omega) n
    simp only [Set.mem_Icc] at e
    rw [h _ (by omega),map_zero,smul_zero]

theorem back_fin (l k m : ℤ) : Function.HasFiniteSupport (back V Y N u v x l k m) := by
  obtain ⟨a,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  refine (Set.finite_Iic (a-l).toNat).subset ?_
  intro i hi
  by_contra e
  apply hi
  simp only [Set.mem_Iic] at e
  simp [back,h (l+i) (by omega)]

def Identity (l k m : ℤ) : Prop :=
  (∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
        (Y u (l*N+k-i*N) (Y v (m+i*N) x) -
          negOnePow l • Y v (l*N+m-i*N) (Y u (k+i*N) x))) =
    ∑ᶠ i : ℕ, cbinom ((k:ℂ)/N) i • Y (V.smul u (l+i) v) (k+m-i*N) x

theorem identity_iff (pos : 0 < N) (cut : Truncated Y) (l k m : ℤ) :
    Identity V Y N u v x l k m ↔
    ((∑ᶠ i, direct Y N u v x l k m i) -
      negOnePow l • (∑ᶠ i, direct Y N v u x l m k i)) = ∑ᶠ i, back V Y N u v x l k m i := by
  have a := direct_fin Y N u v x pos cut l k m
  have b := direct_fin Y N v u x pos cut l m k
  have c : Function.HasFiniteSupport (fun i => negOnePow l • direct Y N v u x l m k i) := by
    apply Set.Finite.subset b
    exact fun _ h e => h (by dsimp only;rw [e,smul_zero])
  rw [smul_finsum,← _root_.finsum_sub_distrib a c]
  unfold Identity direct back
  simp only [smul_sub,smul_comm (negOnePow l)]

#print axioms bounds
#print axioms identity_iff
end MonsterRoute.Channels
