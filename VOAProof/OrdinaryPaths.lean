import ForwardChannels

/-! Read one homogeneous ordered channel from genuine ordinary
intertwiners. The analytic input is a single product–iterate
equality on the positive overlap, in the usual complete sums
over complex modes. A zero path handles incompatible phases. -/
noncomputable section
namespace MonsterRoute.Channels
open Complex VOA VOA.Huang.MatrixCoeff VOA.Huang.HuangODEProduct Module
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Aligned (p : ℂ) (s : ℤ → ℂ) (F : ℂ → ℂ) : Prop :=
  (∀ n : ℤ, F (p-n-1) = s n) ∧ ∀ a, a ∉ Set.range (fun n : ℤ => p-n-1) → F a = 0

def complete (F : ℂ → ℂ) (z : ℂ) := ∑' a : ℂ, F a * z^(-a-1)

theorem Aligned.read {p : ℂ} {s : ℤ → ℂ} {F : ℂ → ℂ} (e : Aligned p s F)
    {z : ℂ} (n : z ≠ 0) : value s z = z^p * complete F z := by
  have inj : Function.Injective (fun i : ℤ => p-i-1) := by
    intro i j h
    simpa using h
  unfold complete value
  have s : Function.support (fun a => F a * z^(-a-1)) ⊆ Set.range (fun i : ℤ => p-i-1) := by
    intro a h
    by_contra n
    exact h (by dsimp only;rw [e.2 a n,zero_mul])
  rw [← inj.tsum_eq s,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [e.1]
  rw [show -(p-i-1)-1 = -p+i by ring,cpow_add _ _ n,cpow_neg,cpow_intCast]
  have : z^p ≠ 0 := cpow_ne_zero_iff.mpr (.inl n)
  field_simp

variable {D : Type} [AddCommGroup D] [Module ℂ D] (W : VertexOperatorAlgebra D)

inductive Path (p : ℂ) : (ℤ → ℂ) → (ℤ → ℂ) → Prop
  | zero : Path p 0 0
  | ordinary {s d : ℤ → ℂ} {A B X Z : LWModule W}
      (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
      (x : X.IsIrreducibleLW) (z : Z.IsIrreducibleLW)
      {M P : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
      {T : OrdVModule W M} {U : OrdVModule W P}
      {I J K L} (i : IsIntertwiningOperator A.isMod T Z.isMod I)
      (j : IsIntertwiningOperator B.isMod X.isMod T J)
      (k : IsIntertwiningOperator U X.isMod Z.isMod K)
      (l : IsIntertwiningOperator A.isMod B.isMod U L)
      {u : A.carrier} {v : B.carrier} {y : X.carrier} {α β γ : ℂ}
      (hu : u ∈ A.isMod.weight α) (hv : v ∈ B.isMod.weight β) (hy : y ∈ X.isMod.weight γ)
      (f : Z.carrier →ₗ[ℂ] ℂ) (σ : ℂ)
      (o : Aligned p s (fun n => prodCoeff I J f u v y n (σ-n)))
      (r : Aligned 0 d (fun n => iterCoeff K L f u v y n (σ-n)))
      (assoc : ∀ t : ℝ, 1 < t → t < 3/2 →
        complete (fun n => prodCoeff I J f u v y n (σ-n)) t =
          complete (fun n => iterCoeff K L f u v y n (σ-n)) ((t:ℂ)-1)) : Path p s d

variable {W}

private theorem zero_regular (a : ℂ) : Regular a (fun _ => 0) :=
  ⟨0,fun _ _ => rfl,0,ratFuchsian_zero a 0,by simp⟩

theorem Path.read (c : C2Cofinite W) {p : ℂ} {s d : ℤ → ℂ} (h : Path W p s d) :
    Regular 1 (fun n => s (-n)) ∧ Regular (-1) d ∧ Forward p s d := by
  cases h with
  | zero => exact ⟨zero_regular _,zero_regular _,fun _ _ _ => by simp [value]⟩
  | ordinary a b x z i j k l u v y f σ o r assoc =>
    refine ⟨?_,?_,?_⟩
    · have q := product_regular c a b x z u v y f σ (σ-p+1) i j
      convert q using 1
      funext n
      rw [← o.1]
      push_cast
      ring_nf
    · have q := iterate_regular c a b x z u v y f σ (-1) k l
      convert q using 1
      funext n
      rw [← r.1]
      ring_nf
    · intro t m n
      have nz : (t:ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by linarith)
      have nz' : (t:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast m.ne')
      rw [o.read nz,r.read nz',assoc t m n,cpow_zero,one_mul]

variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (N : ℕ)
    (u v : A) (x : M) (f : M →ₗ[ℂ] ℂ)

def Reads (W : VertexOperatorAlgebra D) (k t : ℤ) : Prop :=
  Path W ((k:ℂ)/N) (outer Y N u v x f k t) (iterated V Y N u v x f t)

theorem of_reads (c : C2Cofinite W) (pos : 0 < N) (deriv : Derivative V Y N)
    (k t : ℤ) (a : Reads V Y N u v x f W k t)
    (b : Reads V Y N v u x f W (t-k+2*N) t) :
    MatchAt V Y N u v x f k t := by
  obtain ⟨l,m,h⟩ := Path.read c a
  obtain ⟨r,_,q⟩ := Path.read c b
  apply match_ordered V Y N u v x f pos deriv k t l _ m h q
  convert r using 1
  funext i
  unfold inner outer
  ring_nf

theorem jacobi_of_reads (c : C2Cofinite W) (pos : 0 < N) (cut : Truncated Y)
    (deriv : Derivative V Y N) {L : Set (M →ₗ[ℂ] ℂ)} (sep : Separates L)
    (j : ℕ) (h : ∀ t, ∀ f ∈ L,
      Reads V Y N u v x f W (-j) t ∧ Reads V Y N v u x f W (t-(-j)+2*N) t)
    (l k m : ℤ) (hk : (k+j)%(N:ℤ)=0) : Identity V Y N u v x l k m :=
  jacobi V Y N u v x pos cut sep j (fun t f hf =>
    of_reads V Y N u v x f c pos deriv _ _ (h t f hf).1 (h t f hf).2) l k m hk

#print axioms jacobi_of_reads
#print axioms Path.read
#print axioms of_reads
end MonsterRoute.Channels
