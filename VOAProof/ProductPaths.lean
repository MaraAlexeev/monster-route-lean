import OrdinaryPaths
import BraidedSupport

/-! A product and an iterate can be read without first constructing
an ambient algebra. Only the outer product index and the first
iterate index need support information. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.Huang.MatrixCoeff Module
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}

abbrev Arrow (A B P : LWModule W) := ↥(intertwiningSpace A.isMod B.isMod P.isMod)

namespace Arrow
variable {A B X Z P M U : LWModule W}

def On (Y : Arrow A B P) (p : ℂ) : Prop :=
  ∀ a, a ∉ Set.range (fun n : ℤ => p-n-1) → ∀ u v, Y.val a u v = 0

theorem on_int {Y : Arrow A B P} (h : IntegralModes (A:=A) (B:=B) (P:=P) Y.val)
    (p : ℤ) : On Y p := by
  intro a ha
  apply h
  rintro ⟨n,rfl⟩
  exact ha ⟨p-n-1,by push_cast;ring⟩

variable (I : Arrow A B P) (J : Arrow P X Z) (K : Arrow B X M) (L : Arrow A M Z)

def Associates : Prop :=
  ∀ {u : A.carrier} {v : B.carrier} {x : X.carrier} {α β γ : ℂ},
    u ∈ A.isMod.weight α → v ∈ B.isMod.weight β → x ∈ X.isMod.weight γ →
    ∀ (f : Z.carrier →ₗ[ℂ] ℂ) (σ : ℂ) (t : ℝ), 1 < t → t < 3/2 →
      complete (fun n => prodCoeff L.val K.val f u v x n (σ-n)) t =
        complete (fun n => iterCoeff J.val I.val f u v x n (σ-n)) ((t:ℂ)-1)

def prod (u : A.carrier) (v : B.carrier) (x : X.carrier) (f : Z.carrier →ₗ[ℂ] ℂ)
    (p σ : ℂ) (n : ℤ) := f (L.val (p-n-1) u (K.val (σ-(p-n-1)) v x))

def iter (u : A.carrier) (v : B.carrier) (x : X.carrier) (f : Z.carrier →ₗ[ℂ] ℂ)
    (σ : ℂ) := iterLine (A:=A) (B:=B) (P:=P) (X:=X) (Z:=Z) I.val J.val u v x f σ

variable {I J K L}

theorem Associates.path (h : Associates I J K L)
    (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
    (r : X.IsIrreducibleLW) (z : Z.IsIrreducibleLW)
    {p : ℂ} (l : On L p) (i : On I 0)
    {u : A.carrier} {v : B.carrier} {x : X.carrier} {α β γ : ℂ}
    (hu : u ∈ A.isMod.weight α) (hv : v ∈ B.isMod.weight β) (hx : x ∈ X.isMod.weight γ)
    (f : Z.carrier →ₗ[ℂ] ℂ) (σ : ℂ) :
    Path W p (prod K L u v x f p σ) (iter I J u v x f σ) := by
  refine Path.ordinary a b r z L.property K.property J.property I.property hu hv hx f σ
    ⟨fun _ => rfl,?_⟩ ⟨?_,?_⟩ (h hu hv hx f σ)
  · intro n hn
    change f (L.val n u (K.val (σ-n) v x)) = 0
    rw [l n hn,map_zero]
  · intro n
    unfold iter iterLine iterCoeff
    push_cast
    ring_nf
  · intro n hn
    change f (J.val (σ-n) (I.val n u v) x) = 0
    rw [i n hn,map_zero,LinearMap.zero_apply,map_zero]

theorem matched (c : C2Cofinite W)
    (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
    (r : X.IsIrreducibleLW) (z : Z.IsIrreducibleLW)
    {R : Arrow B A P} {S : Arrow A X U} {T : Arrow B U Z}
    (h : Associates I J K L) (g : Associates R J S T)
    (sk : Skew (A:=A) (B:=B) (P:=P) I.val R.val)
    {p σ : ℂ} (l : On L p) (t : On T (σ-p+2)) (i : On I 0) (j : On R 0)
    {u : A.carrier} {v : B.carrier} {x : X.carrier} {α β γ : ℂ}
    (hu : u ∈ A.isMod.weight α) (hv : v ∈ B.isMod.weight β) (hx : x ∈ X.isMod.weight γ)
    (f : Z.carrier →ₗ[ℂ] ℂ) :
    Matches p (prod K L u v x f p σ) (fun n => prod S T v u x f (σ-p+2) σ (-n))
      (iter I J u v x f σ) := by
  obtain ⟨o,d,e⟩ := (h.path a b r z l i hu hv hx f σ).read c
  obtain ⟨q,_,y⟩ := (g.path b a r z t j hv hu hx f σ).read c
  apply forward_matches o q d (Skew.reversed I.property R.property J.property sk u v x f σ) e
  simp only [neg_neg]
  exact y

#print axioms matched
end Arrow
end MonsterRoute.Channels
