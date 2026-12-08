import PhaseSpan

/-! Both projections of a simultaneous product fill the expected phases.
No information about multiplicities of intertwining operators is used. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

local notation "m" => act V W
local infixl:70 " ⊙ " => join V W
variable {V W} {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}
  {U X Y : Submodule ℂ (A × B)}

structure Cycle (g : Aut V) (z : Aut W) (n : ℕ) : Prop where
  pos : 0 < n
  per : g^n = 1
  per' : z^n = 1
  simple : V.IsSimple
  simple' : W.IsSimple

structure Covers (g : Aut V) (z : Aut W) (a : ℂ) (X : Space) : Prop where
  phase : ∀ p ∈ X, p.1 ∈ part g a ∧ p.2 ∈ part z a
  fst : ∀ x ∈ part g a, ∃ y, (x,y) ∈ X
  snd : ∀ y ∈ part z a, ∃ x, (x,y) ∈ X

def Live (X : Space) := (∃ p ∈ X, p.1 ≠ 0) ∧ (∃ p ∈ X, p.2 ≠ 0)

def Faithful (X : Space) :=
  (∀ y, (0,y) ∈ X → y = 0) ∧ (∀ x, (x,0) ∈ X → x = 0)

theorem Faithful.unique (t : Faithful X) {x y y'} (h : (x,y) ∈ X) (k : (x,y') ∈ X) : y = y' := by
  exact sub_eq_zero.mp (t.1 _ (by simpa using X.sub_mem h k))

theorem Covers.product (h : Covers g z a X) (k : Covers g z b Y)
    (c : Cycle g z n) (r : a^n = 1) (na : a ≠ 0) (nb : b ≠ 0) (live : Live Y) :
    Covers g z (a*b) (X ⊙ Y) := by
  constructor
  · have inc : X ⊙ Y ≤ (part g (a*b)).prod (part z (a*b)) :=
      bound V W (fun _ hx _ hy i =>
        ⟨multiply (h.phase _ hx).1 (k.phase _ hy).1 i,multiply (h.phase _ hx).2 (k.phase _ hy).2 i⟩)
    exact fun _ hp => inc hp
  · obtain ⟨p,hp,ne⟩ := live.1
    have inc := phase_span c.simple c.pos c.per na nb r (k.phase _ hp).1 ne
      ((X ⊙ Y).map (LinearMap.fst ℂ A B)) (by
        intro x hx i
        obtain ⟨y,hy⟩ := h.fst x hx
        exact ⟨_,basic V W hy hp i,rfl⟩)
    intro x hx
    obtain ⟨⟨u,v⟩,t,e⟩ := inc hx
    change u = x at e
    exact ⟨v,e ▸ t⟩
  · obtain ⟨p,hp,ne⟩ := live.2
    have inc := phase_span c.simple' c.pos c.per' na nb r (k.phase _ hp).2 ne
      ((X ⊙ Y).map (LinearMap.snd ℂ A B)) (by
        intro y hy i
        obtain ⟨x,hx⟩ := h.snd y hy
        exact ⟨_,basic V W hx hp i,rfl⟩)
    intro y hy
    obtain ⟨⟨u,v⟩,t,e⟩ := inc hy
    change v = y at e
    exact ⟨u,e ▸ t⟩

theorem Covers.powers (h : Covers g z 1 U) (k : Covers g z a X)
    (c : Cycle g z n) (r : a^n = 1) (na : a ≠ 0) (live : Live X) (i) :
    Covers g z (a^i) (series V W U X i) := by
  induction i with
  | zero => rw [pow_zero,series]; exact h
  | succ i ih =>
    rw [pow_succ,series]
    exact ih.product k c (by rw [← pow_mul,mul_comm,pow_mul,r,one_pow]) (pow_ne_zero _ na) na live

theorem Covers.scaled (h : Covers g z a X) {t : ℂ} (nz : t ≠ 0) :
    Covers g z a (X.map (scale t)) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(h.phase _ hp).1,(part z a).smul_mem t (h.phase _ hp).2⟩
  · intro x hx
    obtain ⟨y,hy⟩ := h.fst x hx
    exact ⟨_,_,hy,rfl⟩
  · intro y hy
    obtain ⟨x,hx⟩ := h.snd _ ((part z a).smul_mem t⁻¹ hy)
    exact ⟨x,_,hx,Prod.ext rfl (smul_inv_smul₀ nz y)⟩

theorem return_faithful (inv : X ⊙ Y = U) (c : Covers g z 1 Y) (f : Faithful U) : Faithful X := by
  constructor
  · intro y hy
    obtain ⟨x,hx⟩ := c.snd W.vacuum (fixed.mpr z.map_vacuum)
    have t := basic V W hy hx (-1)
    rw [inv] at t
    change (V.smul 0 _ x,W.smul y _ W.vacuum) ∈ U at t
    rw [V.smul_zero_left,W.smul_vacuum_neg_one] at t
    exact f.1 _ t
  · intro x hx
    obtain ⟨y,hy⟩ := c.fst V.vacuum (fixed.mpr g.map_vacuum)
    have t := basic V W hx hy (-1)
    rw [inv] at t
    change (V.smul x _ V.vacuum,W.smul 0 _ y) ∈ U at t
    rw [V.smul_vacuum_neg_one,W.smul_zero_left] at t
    exact f.2 _ t

#print axioms Covers.powers
end MonsterRoute.Products
