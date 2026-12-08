import TableJacobi

/-! Close a family of homogeneous pairs under negative products, keeping
track of the exact weight. At weight zero only the paired vacuum remains. -/
noncomputable section
namespace MonsterRoute.Tables
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)
local notation "m" => act V W
local notation "vac" => (V.vacuum,W.vacuum)

variable (U : ℤ → Set (A × B))

inductive Word : ℤ → A × B → Prop
  | atom {p x} : x ∈ U p → Word p x
  | zero (p) : Word p 0
  | add {p x y} : Word p x → Word p y → Word p (x+y)
  | scale {p x} (c : ℂ) : Word p x → Word p (c • x)
  | node {p q x y} (k : ℤ) : k < 0 → p < p+q-k-1 → q < p+q-k-1 →
      Word p x → Word q y → Word (p+q-k-1) (m x k y)

def layer (p : ℤ) : Space where
  carrier := {x | Word V W U p x}
  zero_mem' := .zero _
  add_mem' := Word.add
  smul_mem' := fun c _ h => Word.scale c h

structure Seeds : Prop where
  grade : ∀ p x, x ∈ U p → x.1 ∈ V.grading p ∧ x.2 ∈ W.grading p
  base : ∀ x ∈ U 0, x ∈ ℂ ∙ vac

variable {V W U} {p q : ℤ} {x y : A × B}

theorem cases_layer (S : ℤ → Submodule ℂ (A × B))
    (a : ∀ p x, x ∈ U p → x ∈ S p)
    (b : ∀ p q x y k, k < 0 → p < p+q-k-1 → q < p+q-k-1 →
      x ∈ layer V W U p → y ∈ layer V W U q → m x k y ∈ S (p+q-k-1))
    (h : x ∈ layer V W U p) : x ∈ S p := by
  change Word V W U p x at h
  induction h with
  | atom e => exact a _ _ e
  | zero _ => exact Submodule.zero_mem _
  | add _ _ i j => exact Submodule.add_mem _ i j
  | scale c _ i => exact Submodule.smul_mem _ c i
  | node k neg lo hi hx hy _ _ => exact b _ _ _ _ k neg lo hi hx hy

namespace Seeds
variable (s : Seeds V W U)
include s

theorem graded (h : x ∈ layer V W U p) : x.1 ∈ V.grading p ∧ x.2 ∈ W.grading p := by
  change Word V W U p x at h
  induction h with
  | atom e => exact s.grade _ _ e
  | zero _ => simp
  | add _ _ i j => exact ⟨Submodule.add_mem _ i.1 j.1,Submodule.add_mem _ i.2 j.2⟩
  | scale c _ i => exact ⟨Submodule.smul_mem _ c i.1,Submodule.smul_mem _ c i.2⟩
  | node k _ _ _ _ _ i j => exact ⟨V.smul_mem_grading i.1 j.1 k,W.smul_mem_grading i.2 j.2 k⟩

theorem below (h : x ∈ layer V W U p) (neg : p < 0) : x = 0 := by
  have e := s.graded h
  rw [V.positivity _ neg,W.positivity _ neg,Submodule.mem_bot,Submodule.mem_bot] at e
  exact Prod.ext e.1 e.2

theorem ground (h : x ∈ layer V W U 0) : x ∈ ℂ ∙ vac := by
  let S : ℤ → Space := fun i => if i = 0 then ℂ ∙ vac else ⊤
  suffices t : x ∈ S 0 by simpa [S] using t
  apply cases_layer S _ _ h
  · intro i z hz
    by_cases e : i = 0
    · subst i; simpa [S] using s.base _ hz
    simp [S,e]
  intro i j a b k _ lo _ ha _
  by_cases e : i+j-k-1 = 0
  · rw [s.below ha (by omega),zero_l]
    exact Submodule.zero_mem _
  simp [S,e]

theorem negative (hx : x ∈ layer V W U p) (hy : y ∈ layer V W U q) (k : ℤ) (neg : k < 0) :
    m x k y ∈ layer V W U (p+q-k-1) := by
  rcases lt_or_ge p 0 with n|a
  · rw [s.below hx n,zero_l]; exact Submodule.zero_mem _
  rcases lt_or_ge q 0 with n|b
  · rw [s.below hy n,zero_r]; exact Submodule.zero_mem _
  by_cases e : k = -1 ∧ p = 0
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (s.ground hx)
    rw [show (0:ℤ)+q- -1-1 = q by ring]
    simp only [act,Prod.smul_fst,Prod.smul_snd,PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_vacuum_left,ite_true]
    exact (layer V W U q).smul_mem c hy
  by_cases f : k = -1 ∧ q = 0
  · obtain ⟨rfl,rfl⟩ := f
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (s.ground hy)
    rw [show p+(0:ℤ)- -1-1 = p by ring]
    simp only [act,Prod.smul_fst,Prod.smul_snd,PreVertexAlgebra.smul_smul_right,V.smul_vacuum_neg_one,W.smul_vacuum_neg_one]
    exact (layer V W U p).smul_mem c hx
  exact Word.node k neg (by omega) (by omega) hx hy

end Seeds
#print axioms Seeds.negative
end MonsterRoute.Tables
