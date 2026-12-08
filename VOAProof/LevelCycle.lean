import GroundTrace

/-! Moving a mode through a trace changes the level. Indexing levels by
all integers makes the identity valid even at the bottom of a module. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier
local notation "T" => s.twist

def level (k : ℤ) := s.w + k / (N:ℂ)
abbrev piece (k : ℤ) := s.twist.weight (level s k)
local instance fin (k : ℤ) : FiniteDimensional ℂ (piece s k) := s.twist.finrank _

def block (i j : ℤ) : End ℂ M →ₗ[ℂ] (piece s i →ₗ[ℂ] piece s j) where
  toFun f := (internalProjTo s.twist.isInternal (level s j)).comp (f.comp (piece s i).subtype)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def tr (k : ℤ) : End ℂ M →ₗ[ℂ] ℂ := (LinearMap.trace ℂ _).comp (block s k k)

theorem tr_eq {k} {f h : End ℂ M} (eq : ∀ x ∈ piece s k, f x = h x) :
    tr s k f = tr s k h := by
  have : block s k k f = block s k k h := by
    apply LinearMap.ext
    intro x
    exact congrArg (internalProjTo s.twist.isInternal _) (eq x x.property)
  exact congrArg (LinearMap.trace ℂ _) this

theorem negative (hn : 0 < N) {k : ℤ} (hk : k < 0) : piece s k = ⊥ := by
  by_contra ne
  have h := s.low _ ne
  have a : (0:ℝ) < N := by exact_mod_cast hn
  have b : (k:ℝ) < 0 := by exact_mod_cast hk
  unfold level at h
  rw [show (k:ℂ)/N = ((k:ℝ)/N : ℝ) by push_cast; rfl] at h
  simp at h
  linarith [div_neg_of_neg_of_pos b a]

theorem tr_negative (hn : 0 < N) {k : ℤ} (hk : k < 0) (f : End ℂ M) : tr s k f = 0 := by
  rw [← (tr s k).map_zero]
  apply tr_eq
  intro x hx
  rw [negative s hn hk,Submodule.mem_bot] at hx
  simp [hx]

theorem factor {i j} (f h : End ℂ M) (hh : ∀ x ∈ piece s i, h x ∈ piece s j) :
    block s i i (f.comp h) = (block s j i f).comp (block s i j h) := by
  apply LinearMap.ext
  intro x
  have e : block s i j h x = ⟨h x,hh x x.property⟩ :=
    internalProjTo_coe s.twist.isInternal _ ⟨h x,hh x x.property⟩
  rw [LinearMap.comp_apply,e]
  rfl

theorem cycle {i j} (f h : End ℂ M) (hf : ∀ x ∈ piece s j, f x ∈ piece s i)
    (hh : ∀ x ∈ piece s i, h x ∈ piece s j) :
    tr s i (f.comp h) = tr s j (h.comp f) := by
  simp only [tr,LinearMap.comp_apply,factor s f h hh,factor s h f hf]
  exact LinearMap.trace_comp_comm' _ _

def idx (N : ℕ) (p t : ℤ) := (p-1)*N+t

theorem lands (hn : 0 < N) (per : g^N = 1) {p u} (hu : u ∈ V.grading p)
    {i j t : ℤ} (e : j = i-t) (x : M) (hx : x ∈ piece s i) :
    s.twist.YM u (idx N p t) x ∈ piece s j := by
  have h := shifts T hn per hu hx (idx N p t)
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : level s i + p - (idx N p t:ℂ)/N - 1 = level s j := by
    unfold level idx
    rw [e]
    push_cast
    field_simp
    ring
  rwa [eq] at h

def pair (p q : ℤ) (u v : A) (t : ℤ) :=
  (s.twist.YM u (idx N p t)).comp (s.twist.YM v (idx N q (-t)))

def revPair (p q : ℤ) (u v : A) (t : ℤ) :=
  (s.twist.YM v (idx N q (-t))).comp (s.twist.YM u (idx N p t))

theorem trace_pair (hn : 0 < N) (per : g^N = 1) {p q u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) (k t : ℤ) :
    tr s k (pair s p q u v t) = tr s (k+t) (revPair s p q u v t) :=
  cycle s _ _ (lands s hn per hu (by omega)) (lands s hn per hv (by omega))

#print axioms trace_pair
end MonsterRoute.Heat
