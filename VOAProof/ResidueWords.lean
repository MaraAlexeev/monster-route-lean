import ResidueBounds

/-! The three residues inside the original vertex algebra, with a
common linear observation in each total degree. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}

variable (V : VertexOperatorAlgebra A) (L : ℕ → A →ₗ[ℂ] N)

def word (u v w : A) (a b l : ℤ) (i j : ℕ) :=
  J l (-1) (fun p => L (i+j) (V.smul u (l+(a+i)-p) (V.smul v (b+j+p) w)))

def tree (u v w : A) (a b l : ℤ) (i j : ℕ) :=
  J ((a:ℂ)+i) 1 (fun p => L (i+j) (V.smul (V.smul u (l+p) v) (a+i+(b+j)-p) w))

def mean (α β : ℂ) (F : ℕ → ℕ → N) :=
  J α 1 (fun i => J β 1 (F i))

theorem word_box (u v w : A) (a b l : ℤ) :
    ∃ d, Boxed d (word V L u v w a b l) := by
  obtain ⟨d,hd⟩ := nested V u v w b (l+a)
  refine ⟨d,fun i j h => ?_⟩
  unfold word
  refine (Jet.congr fun p => ?_).trans (Jet.zero _ _)
  have e := hd (j+p) (i+j) (.inr (by omega))
  rw [show l+a+((i+j:ℕ):ℤ)-((j+p:ℕ):ℤ) = l+(a+i)-p by omega,
    show b+((j+p:ℕ):ℤ) = b+j+p by omega] at e
  rw [e,map_zero]

theorem tree_box (u v w : A) (a b l : ℤ) :
    ∃ d, Boxed d (tree V L u v w a b l) := by
  obtain ⟨d,hd⟩ := iterated V u v w l (a+b)
  refine ⟨d,fun i j h => ?_⟩
  unfold tree
  refine (Jet.congr fun p => ?_).trans (Jet.zero _ _)
  have e := hd p (i+j) (.inr (by omega))
  rw [show a+b+((i+j:ℕ):ℤ)-p = a+i+(b+j)-p by omega] at e
  rw [e,map_zero]

def last (n : ℕ) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N) (x : M)
    (h k m a b : ℤ) (d : ℕ) : A →ₗ[ℂ] N :=
  { toFun := fun u => f (Y u (h+k+m-(a+b+d)*n) x)
    map_add' := by intros; simp
    map_smul' := by intros; simp }

theorem last_swap (n : ℕ) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N) (x : M)
    (h k m a b : ℤ) :
    last n Y f x h m k b a = last n Y f x h k m a b := by
  funext d
  apply LinearMap.ext
  intro u
  simp only [last,LinearMap.coe_mk,AddHom.coe_mk,add_comm b a,add_right_comm h m k]

#print axioms word_box
#print axioms tree_box
end MonsterRoute.Fractional.Residue
end
