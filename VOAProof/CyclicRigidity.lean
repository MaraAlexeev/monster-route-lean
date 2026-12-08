import PrimitiveMatch

/-! A fixed algebra and its action on a single primitive phase determine
a simple self-dual cyclic extension up to conformal isomorphism. -/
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

namespace Match
variable (D : Match g z a)
variable {F : InvariantForm V} {Q : InvariantForm W}

theorem vir_phase {x} (h : x ∈ part g b) (j : ℕ) : (V.L 1 ^ j) x ∈ part g b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply]
    have t := multiply (fixed.mpr g.map_omega) ih (1+1)
    rw [one_mul] at t
    exact t

theorem fixed_pair (c : Cycle g z n) (inv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    {x} (hx : x ∈ part g 1) (y) : F.form x y = Q.form (D.f x) (D.f y) := by
  have vac (v) : F.form V.vacuum v = Q.form W.vacuum (D.f v) := by
    apply DoubleCover.by_grade V (fun u => F.form V.vacuum u = Q.form W.vacuum (D.f u)) _
      (fun _ _ h k => by rw [map_add,map_add,map_add,h,k])
    intro d u hu
    by_cases e : d = 0
    · subst d
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le hu)
      rw [map_smul,map_smul,D.vac,map_smul,norm]
    rw [F.orthogonal_of_ne (Ne.symm e) V.vacuum_mem hu,Q.orthogonal_of_ne (Ne.symm e) W.vacuum_mem (D.grade hu)]
  refine by_part c.pos c.per one_ne_zero (one_pow n)
    (fun u => F.form u y = Q.form (D.f u) (D.f y)) ?_
    (fun _ _ h k => by simp only [map_add,LinearMap.add_apply,h,k]) hx
  intro d u hu pu
  have eq : F.form (V.smul u (-1) V.vacuum) y =
      Q.form (W.smul (D.f u) (-1) W.vacuum) (D.f y) := by
    rw [inv _ _ hu,iq _ _ (D.grade hu)]
    have t (j k) : F.form V.vacuum (V.smul ((V.L 1 ^ j) u) k y) =
        Q.form W.vacuum (W.smul ((W.L 1 ^ j) (D.f u)) k (D.f y)) := by
      rw [vac,D.acts _ (fixed.mp (vir_phase pu j)),D.powers]
    simp only [t]
  rwa [V.smul_vacuum_neg_one,W.smul_vacuum_neg_one] at eq

theorem opposite (c : Cycle g z n) (pr : IsPrimitiveRoot a n)
    (inv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    {y w} (hy : y ∈ part g a⁻¹) (hw : w ∈ part z a⁻¹)
    (agree : ∀ v ∈ part g a, F.form y v = Q.form w (D.f v))
    {x} (hx : x ∈ part g a) (i) : D.f (V.smul x i y) = W.smul (D.f x) i w := by
  have nz := pr.ne_zero c.pos.ne'
  have h := multiply hx hy i
  have k := multiply (D.gen.1 hx) hw i
  rw [mul_inv_cancel₀ nz] at h k
  apply sub_eq_zero.mp
  apply detect_fixed iq rq c.pos c.per' ((part z 1).sub_mem (D.base.1 h) k)
  intro t ht
  obtain ⟨u,hu,rfl⟩ := D.base.2.2 ht
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,← D.fixed_pair c inv iq norm h]
  refine by_part c.pos c.per nz pr.pow_eq_one
    (fun v => F.form (V.smul v i y) u = Q.form (W.smul (D.f v) i w) (D.f u)) ?_
    (fun _ _ p q => by simp only [map_add,V.smul_add_left,W.smul_add_left,LinearMap.add_apply,p,q]) hx
  intro d v hv pv
  rw [inv _ _ hv,iq _ _ (D.grade hv)]
  have eq (j k) : F.form y (V.smul ((V.L 1 ^ j) v) k u) =
      Q.form w (W.smul ((W.L 1 ^ j) (D.f v)) k (D.f u)) := by
    have t := multiply (vir_phase pv j) hu k
    rw [mul_one] at t
    rw [agree _ t,D.on_right (fixed.mp hu),D.powers]
  simp only [eq]

def graph (b : ℂ) : Space :=
  ((part g b).comap (LinearMap.fst ℂ A B)) ⊓
    LinearMap.ker (D.f.comp (LinearMap.fst ℂ A B) - LinearMap.snd ℂ A B)

theorem graph_mem {b} {p : P} : p ∈ D.graph b ↔ p.1 ∈ part g b ∧ D.f p.1 = p.2 := by
  simp [graph,sub_eq_zero]

theorem cover (h : Set.BijOn D.f (part g b) (part z b)) : Covers g z b (D.graph b) := by
  refine ⟨fun p hp => ?_,fun x hx => ⟨D.f x,D.graph_mem.mpr ⟨hx,rfl⟩⟩,?_⟩
  · obtain ⟨t,e⟩ := D.graph_mem.mp hp
    exact ⟨t,e ▸ h.1 t⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := h.2.2 hy
    exact ⟨x,D.graph_mem.mpr ⟨hx,e⟩⟩

theorem graph_left (b) : (D.graph 1 ⊙ D.graph b) = D.graph b := by
  apply le_antisymm
  · apply bound
    intro p hp q hq i
    obtain ⟨t,e⟩ := D.graph_mem.mp hp
    obtain ⟨s,d⟩ := D.graph_mem.mp hq
    have r := multiply t s i
    rw [one_mul] at r
    exact D.graph_mem.mpr ⟨r,by simp only [act,D.acts _ (fixed.mp t),e,d]⟩
  · intro p hp
    have v : (V.vacuum,W.vacuum) ∈ D.graph 1 := D.graph_mem.mpr ⟨fixed.mpr g.map_vacuum,D.vac⟩
    simpa [act,PreVertexAlgebra.smul_vacuum_left] using basic V W v hp (-1)

theorem graph_right (b) : (D.graph b ⊙ D.graph 1) = D.graph b := by
  apply le_antisymm
  · apply bound
    intro p hp q hq i
    obtain ⟨t,e⟩ := D.graph_mem.mp hp
    obtain ⟨s,d⟩ := D.graph_mem.mp hq
    have r := multiply t s i
    rw [mul_one] at r
    exact D.graph_mem.mpr ⟨r,by simp only [act,D.on_right (fixed.mp s),e,d]⟩
  · intro p hp
    have v : (V.vacuum,W.vacuum) ∈ D.graph 1 := D.graph_mem.mpr ⟨fixed.mpr g.map_vacuum,D.vac⟩
    simpa [act,V.smul_vacuum_neg_one,W.smul_vacuum_neg_one] using basic V W hp v (-1)

include D in
theorem rigid_over (v : StronglyRational V) (w : StronglyRational W)
    (pos : 0 < n) (per : g^n = 1) (per' : z^n = 1) (pr : IsPrimitiveRoot a n)
    (occupied : ∃ x ∈ part g a, x ≠ 0) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧
      (∀ x ∈ part g 1, j.f x = D.f x) ∧ ∀ x, j.f (g x) = z (j.f x) := by
  have c : Cycle g z n := ⟨pos,per,per',v.simple,w.simple⟩
  obtain ⟨F,inv,rad,p⟩ := DoubleCover.normalized v
  obtain ⟨Q,iq,rq,q⟩ := DoubleCover.normalized w
  obtain ⟨y,hy,t,ht,ny,nt,eq⟩ := D.dual_seed c pr occupied inv iq rad rq
  obtain ⟨x,hx,ne⟩ := occupied
  have h : (x,D.f x) ∈ D.graph a := D.graph_mem.mpr ⟨hx,rfl⟩
  have nf : D.f x ≠ 0 := fun e => ne (D.gen.2.1 hx (Submodule.zero_mem _) (e.trans (map_zero D.f).symm))
  suffices ∃ j : Inclusion V W, Function.Bijective j.f ∧
      (∀ x y, (x,y) ∈ D.graph 1 → j.f x = y) ∧ ∀ x, j.f (g x) = z (j.f x) by
    obtain ⟨j,b,ext,eq⟩ := this
    exact ⟨j,b,fun x hx => ext x _ (D.graph_mem.mpr ⟨hx,rfl⟩),eq⟩
  apply seed_over c pr (D.cover D.base) (D.cover D.gen)
    ⟨D.graph_left _,D.graph_left _,D.graph_right _⟩ ⟨⟨_,h,ne⟩,⟨_,h,nf⟩⟩ _
    (D.graph_mem.mpr ⟨fixed.mpr g.map_vacuum,D.vac⟩)
    (D.graph_mem.mpr ⟨fixed.mpr g.map_omega,D.om⟩) (y,t) hy ht ny nt
  · intro u hu i
    obtain ⟨r,e⟩ := D.graph_mem.mp hu
    have j := multiply r hy i
    rw [mul_inv_cancel₀ (pr.ne_zero pos.ne')] at j
    exact D.graph_mem.mpr ⟨j,by simpa only [act,e] using D.opposite c pr inv iq rq (p.trans q.symm) hy ht eq r i⟩
  · constructor
    · intro b hb
      exact (D.graph_mem.mp hb).2.symm.trans (map_zero D.f)
    · intro b hb
      obtain ⟨s,e⟩ := D.graph_mem.mp hb
      exact D.base.2.1 s (Submodule.zero_mem _) (e.trans (map_zero D.f).symm)
include D in
theorem rigid (v : StronglyRational V) (w : StronglyRational W)
    (pos : 0 < n) (per : g^n = 1) (per' : z^n = 1) (pr : IsPrimitiveRoot a n)
    (occupied : ∃ x ∈ part g a, x ≠ 0) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨j,b,_⟩ := D.rigid_over v w pos per per' pr occupied
  exact ⟨j,b⟩

end Match
#print axioms Match.rigid
#check Match.rigid
end MonsterRoute.Products
