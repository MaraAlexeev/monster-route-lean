import JointProducts

/-! Calculus of simultaneous mode spans in two theories. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

local notation "m" => act V W
def join (X Y : Space) : Space :=
  Submodule.span ℂ {p | ∃ x ∈ X, ∃ y ∈ Y, ∃ n, p = m x n y}
local infixl:70 " ⊙ " => join V W

theorem basic {X Y : Space} {x y} (h : x ∈ X) (k : y ∈ Y) (n) : m x n y ∈ X ⊙ Y :=
  Submodule.subset_span ⟨x,h,y,k,n,rfl⟩

theorem bound {X Y Z : Space} (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ n, m x n y ∈ Z) : X ⊙ Y ≤ Z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,n,rfl⟩
  exact h x hx y hy n

theorem mono {X Y Z T : Space} (h : X ≤ Z) (k : Y ≤ T) : X ⊙ Y ≤ Z ⊙ T :=
  bound V W fun _ p _ q => basic V W (h p) (k q)

def left (x : P) (n : ℤ) : (A × B) →ₗ[ℂ] (A × B) where
  toFun := m x n
  map_add' := by intros; simp [act,PreVertexAlgebra.smul_add_right]
  map_smul' := by intros; simp [act,PreVertexAlgebra.smul_smul_right]

def right (y : P) (n : ℤ) : (A × B) →ₗ[ℂ] (A × B) where
  toFun := fun x => m x n y
  map_add' := by intros; simp [act,PreVertexAlgebra.smul_add_left]
  map_smul' := by intros; simp [act,PreVertexAlgebra.smul_smul_left]

theorem assoc (X Y Z : Space) : (X ⊙ Y) ⊙ Z = X ⊙ (Y ⊙ Z) := by
  apply le_antisymm
  · apply bound
    intro u hu z hz n
    have t : X ⊙ Y ≤ (X ⊙ (Y ⊙ Z)).comap (right V W z n) := by
      apply bound
      intro x hx y hy i
      exact (rebracket V W _ x y z).mp (fun p q =>
        basic V W hx (basic V W hy hz q) p) i n
    exact t hu
  · apply bound
    intro x hx u hu n
    have t : Y ⊙ Z ≤ ((X ⊙ Y) ⊙ Z).comap (left V W x n) := by
      apply bound
      intro y hy z hz i
      exact (rebracket V W _ x y z).mpr (fun p q =>
        basic V W (basic V W hx hy p) hz q) n i
    exact t hu

def scale (t : ℂ) : (A × B) →ₗ[ℂ] (A × B) :=
  (LinearMap.id : A →ₗ[ℂ] A).prodMap (t • LinearMap.id)

theorem rescale (X Y : Space) (t s : ℂ) :
    X.map (scale t) ⊙ Y.map (scale s) = (X ⊙ Y).map (scale (t*s)) := by
  have eq (x y : P) (n) : m (scale t x) n (scale s y) = scale (t*s) (m x n y) := by
    change (V.smul x.1 n y.1,W.smul (t • x.2) n (s • y.2)) = (_, (t*s) • W.smul x.2 n y.2)
    rw [W.smul_smul_left,W.smul_smul_right,smul_smul]
    rfl
  apply le_antisymm
  · apply bound
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ n
    exact ⟨_,basic V W hx hy n,(eq x y n).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply bound
    intro x hx y hy n
    rw [Submodule.mem_comap,← eq]
    exact basic V W (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy) n

def series (U X : Space) : ℕ → Space
  | 0 => U
  | i+1 => join V W (series U X i) X

structure Based (U X : Space) : Prop where
  unit : U ⊙ U = U
  l : U ⊙ X = X
  r : X ⊙ U = X

variable {V W}
variable {U X Y : Submodule ℂ (A × B)}
namespace Based
variable (h : Based V W U X)
include h

theorem right_unit (n) : (series V W U X n ⊙ U) = series V W U X n := by
  cases n with
  | zero => exact h.unit
  | succ n => rw [series,assoc,h.r]

theorem left_unit (n) : (U ⊙ series V W U X n) = series V W U X n := by
  induction n with
  | zero => exact h.unit
  | succ n ih => rw [series,← assoc,ih]

theorem add (i j) : (series V W U X i ⊙ series V W U X j) = series V W U X (i+j) := by
  induction j with
  | zero => exact h.right_unit i
  | succ j ih => rw [series,← assoc,ih,← series,Nat.add_succ]

omit h in
theorem scaled (t : ℂ) (n) :
    series V W U (X.map (scale t)) n = (series V W U X n).map (scale (t^n)) := by
  induction n with
  | zero =>
    have p : scale (A := A) (B := B) 1 = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact Prod.ext rfl (one_smul ℂ x.2)
    simp only [series,pow_zero,p,Submodule.map_id]
  | succ n ih => rw [series,ih,rescale,pow_succ,series]

theorem inverse (j : Based V W U Y) (xy : X ⊙ Y = U) (n : ℕ) :
    (series V W U X n ⊙ series V W U Y n) = U := by
  induction n with
  | zero => exact h.unit
  | succ n ih =>
    have p : series V W U Y (n+1) = Y ⊙ series V W U Y n := by
      have t := j.add 1 n
      rw [series,series,j.l,add_comm 1] at t
      exact t.symm
    rw [p,series,← assoc,assoc V W _ X Y,xy,h.right_unit,ih]

end Based
#print axioms assoc
#print axioms Based.inverse
end MonsterRoute.Products
