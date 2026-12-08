import FirstSector

/-! A simultaneous phase comparison can be multiplied by another one even
when the left and right phase labels differ. A right inverse under the span
of all products forces both projections to be faithful, and hence preserves
the exact order of each phase by the vacuum line. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W} {n : ℕ} {a b d e : ℂ}
local notation "Space" => Submodule ℂ (A × B)
local infixl:70 " ⊙ " => join V W
variable {U X Y : Submodule ℂ (A × B)}

structure Anchor (g : Aut V) (z : Aut W) (U : Space) : Prop where
  cover : Covers g z 1 U
  faithful : Faithful U
  vac : (V.vacuum,W.vacuum) ∈ U
  om : (V.conformalVector,W.conformalVector) ∈ U
  unit : U ⊙ U = U

structure Strip (g : Aut V) (z : Aut W) (U : Space) (a b : ℂ) (X : Space) : Prop where
  left_ne : a ≠ 0
  right_ne : b ≠ 0
  phase : ∀ p ∈ X, p.1 ∈ part g a ∧ p.2 ∈ part z b
  based : Based V W U X
  inv : ∃ Y, X ⊙ Y = U

namespace Strip
variable (s : Strip g z U a b X) (u : Anchor g z U) (c : Cycle g z n)
include s

theorem mul (t : Strip g z U d e Y) : Strip g z U (a*d) (b*e) (X ⊙ Y) := by
  have inc : X ⊙ Y ≤ (part g (a*d)).prod (part z (b*e)) :=
    bound V W fun _ hx _ hy i =>
      ⟨multiply (s.phase _ hx).1 (t.phase _ hy).1 i,multiply (s.phase _ hx).2 (t.phase _ hy).2 i⟩
  obtain ⟨P,p⟩ := s.inv
  obtain ⟨Q,q⟩ := t.inv
  refine ⟨mul_ne_zero s.left_ne t.left_ne,mul_ne_zero s.right_ne t.right_ne,fun _ h => inc h,
    ⟨s.based.unit,by rw [← assoc,s.based.l],by rw [assoc,t.based.r]⟩,Q ⊙ P,?_⟩
  rw [← assoc,assoc V W X Y Q,q,s.based.r,p]

include u in
theorem pow (i : ℕ) : Strip g z U (a^i) (b^i) (series V W U X i) := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,series]
    exact ⟨one_ne_zero,one_ne_zero,u.cover.phase,⟨u.unit,u.unit,u.unit⟩,U,u.unit⟩
  | succ i ih => rw [pow_succ,pow_succ,series]; exact ih.mul s

include u c
theorem live : Live X := by
  obtain ⟨Y,rfl⟩ := s.inv
  constructor
  · by_contra! h
    have t : X ⊙ Y ≤ LinearMap.ker (LinearMap.fst ℂ A B) := by
      apply bound
      intro x hx y _ i
      change V.smul x.1 i y.1 = 0
      rw [h x hx,V.smul_zero_left]
    exact vac_ne c.simple (t u.vac)
  · by_contra! h
    have t : X ⊙ Y ≤ LinearMap.ker (LinearMap.snd ℂ A B) := by
      apply bound
      intro x hx y _ i
      change W.smul x.2 i y.2 = 0
      rw [h x hx,W.smul_zero_left]
    exact vac_ne c.simple' (t u.vac)

theorem spread_left {p : A × B} (hp : p ∈ X) (ne : p.1 ≠ 0) (S : Submodule ℂ A)
    (h : ∀ x ∈ U, ∀ i, V.smul x.1 i p.1 ∈ S) : part g a ≤ S := by
  have t := phase_span c.simple c.pos c.per one_ne_zero s.left_ne (one_pow n)
    (s.phase p hp).1 ne S (fun x hx i => by
      obtain ⟨y,hy⟩ := u.cover.fst x hx
      exact h _ hy i)
  rwa [one_mul] at t

theorem spread_right {p : A × B} (hp : p ∈ X) (ne : p.2 ≠ 0) (S : Submodule ℂ B)
    (h : ∀ x ∈ U, ∀ i, W.smul x.2 i p.2 ∈ S) : part z b ≤ S := by
  have t := phase_span c.simple' c.pos c.per' one_ne_zero s.right_ne (one_pow n)
    (s.phase p hp).2 ne S (fun x hx i => by
      obtain ⟨y,hy⟩ := u.cover.snd x hx
      exact h _ hy i)
  rwa [one_mul] at t

theorem fst (x) (hx : x ∈ part g a) : ∃ y, (x,y) ∈ X := by
  obtain ⟨p,hp,ne⟩ := (s.live u c).1
  have inc := s.spread_left u c hp ne (X.map (LinearMap.fst ℂ A B))
    (fun _ h i => ⟨_,s.based.l ▸ basic V W h hp i,rfl⟩)
  obtain ⟨⟨v,w⟩,t,e⟩ := inc hx
  change v = x at e
  exact ⟨w,e ▸ t⟩

theorem snd (y) (hy : y ∈ part z b) : ∃ x, (x,y) ∈ X := by
  obtain ⟨p,hp,ne⟩ := (s.live u c).2
  have inc := s.spread_right u c hp ne (X.map (LinearMap.snd ℂ A B))
    (fun _ h i => ⟨_,s.based.l ▸ basic V W h hp i,rfl⟩)
  obtain ⟨⟨v,w⟩,t,e⟩ := inc hy
  change w = y at e
  exact ⟨v,e ▸ t⟩

theorem faithful : Faithful X := by
  obtain ⟨Y,eq⟩ := s.inv
  constructor
  · intro y hy
    by_contra ne
    have inc := s.spread_right u c hy ne (X.comap (LinearMap.inr ℂ A B)) (by
      intro x hx i
      have t := basic V W hx hy i
      rw [s.based.l] at t
      simpa only [Submodule.mem_comap,LinearMap.inr_apply,act,V.smul_zero_right] using t)
    have t : X ⊙ Y ≤ LinearMap.ker (LinearMap.snd ℂ A B) := by
      apply bound
      intro x hx p hp i
      have m : (0,x.2) ∈ X := inc (s.phase _ hx).2
      have z := basic V W m hp i
      rw [eq] at z
      exact u.faithful.1 (W.smul x.2 i p.2) (by simpa only [act,V.smul_zero_left] using z)
    rw [eq] at t
    exact vac_ne c.simple' (t u.vac)
  · intro x hx
    by_contra ne
    have inc := s.spread_left u c hx ne (X.comap (LinearMap.inl ℂ A B)) (by
      intro y hy i
      have t := basic V W hy hx i
      rw [s.based.l] at t
      simpa only [Submodule.mem_comap,LinearMap.inl_apply,act,W.smul_zero_right] using t)
    have t : X ⊙ Y ≤ LinearMap.ker (LinearMap.fst ℂ A B) := by
      apply bound
      intro v hv p hp i
      have m : (v.1,0) ∈ X := inc (s.phase _ hv).1
      have z := basic V W m hp i
      rw [eq] at z
      exact u.faithful.2 (V.smul v.1 i p.1) (by simpa only [act,W.smul_zero_left] using z)
    rw [eq] at t
    exact vac_ne c.simple (t u.vac)

theorem trivial_iff : a = 1 ↔ b = 1 := by
  have f := s.faithful u c
  constructor
  · rintro rfl
    obtain ⟨y,hy⟩ := s.fst u c _ (fixed.mpr g.map_vacuum)
    have low : y ∈ W.grading 0 := by
      rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff,Int.cast_zero,zero_smul]
      have t := basic V W u.om hy 1
      rw [s.based.l] at t
      change (V.L 0 V.vacuum,W.L 0 y) ∈ X at t
      rw [V.L_zero_grading _ V.vacuum_mem,Int.cast_zero,zero_smul] at t
      exact f.1 _ t
    have ne : y ≠ 0 := fun e => vac_ne c.simple (f.2 _ (e ▸ hy))
    have fix : z y = y := by
      obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (W.vacuum_grade.le low)
      rw [map_smul,z.map_vacuum]
    exact (smul_left_injective ℂ ne) ((mem.mp (s.phase _ hy).2).symm.trans (fix.trans (one_smul ℂ _).symm))
  · rintro rfl
    obtain ⟨x,hx⟩ := s.snd u c _ (fixed.mpr z.map_vacuum)
    have low : x ∈ V.grading 0 := by
      rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff,Int.cast_zero,zero_smul]
      have t := basic V W u.om hx 1
      rw [s.based.l] at t
      change (V.L 0 x,W.L 0 W.vacuum) ∈ X at t
      rw [W.L_zero_grading _ W.vacuum_mem,Int.cast_zero,zero_smul] at t
      exact f.2 _ t
    have ne : x ≠ 0 := fun e => vac_ne c.simple' (f.1 _ (e ▸ hx))
    have fix : g x = x := by
      obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le low)
      rw [map_smul,g.map_vacuum]
    exact (smul_left_injective ℂ ne) ((mem.mp (s.phase _ hx).1).symm.trans (fix.trans (one_smul ℂ _).symm))

theorem order (i : ℕ) : a^i = 1 ↔ b^i = 1 := (s.pow u i).trivial_iff u c

theorem primitive {k : ℕ} (pa : IsPrimitiveRoot a k) : IsPrimitiveRoot b k :=
  ⟨(s.order u c _).mp pa.pow_eq_one,fun i h => pa.dvd_of_pow_eq_one i ((s.order u c i).mpr h)⟩

theorem same_cover (ab : a = b) : Covers g z a X := by
  subst b
  exact ⟨s.phase,s.fst u c,s.snd u c⟩

theorem identify (pa : IsPrimitiveRoot a n) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧ ∀ x y, (x,y) ∈ U → j.f x = y := by
  obtain ⟨k,hk,per,fx⟩ := relabel c.pos c.per' pa (s.primitive u c pa)
  have c' : Cycle g (z^k) n := ⟨c.pos,c.per,per,c.simple,c.simple'⟩
  have u' : Anchor g (z^k) U := by
    refine ⟨⟨fun p hp => ⟨(u.cover.phase p hp).1,
      fixed.mpr ((fx _).mpr (fixed.mp (u.cover.phase p hp).2))⟩,u.cover.fst,
      fun y hy => u.cover.snd _ (fixed.mpr ((fx _).mp (fixed.mp hy)))⟩,u.faithful,u.vac,u.om,u.unit⟩
  have s' : Strip g (z^k) U a a X := ⟨s.left_ne,s.left_ne,fun p hp =>
    ⟨(s.phase p hp).1,mem.mpr (by rw [power (s.phase p hp).2 k,hk])⟩,s.based,s.inv⟩
  have xp := u'.cover.powers (s'.same_cover u' c' rfl) c' pa.pow_eq_one s.left_ne (s'.live u' c')
  have last := xp n
  rw [pa.pow_eq_one] at last
  obtain ⟨d,nd,ret⟩ := scalar_return c' u'.cover last ((s'.pow u' n).faithful u' c')
    u.om (s.based.left_unit n)
  obtain ⟨t,nt,wrap⟩ := closes c.pos nd ret
  obtain ⟨j,bij,h,_⟩ := close_graph_over c' pa s.based u.faithful u.vac u.om wrap
    (fun i => (xp i).scaled (pow_ne_zero _ nt))
  exact ⟨j,bij,h⟩
end Strip

#print axioms Strip.mul
#print axioms Strip.order
#print axioms Strip.identify
end MonsterRoute.Products
