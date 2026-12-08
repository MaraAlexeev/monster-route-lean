import Classes

/-! In an extension with two sectors, the fixed algebra controls the
invariant pairing on each sector up to scale. Here we set up transport
of adjoints and the orthogonal parity decomposition. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}

def pos (g : Aut V) : A →ₗ[ℂ] A :=
  (2:ℂ)⁻¹ • (LinearMap.id + g.toLinearEquiv.toLinearMap)
def neg (g : Aut V) : A →ₗ[ℂ] A := LinearMap.id - pos g

theorem split (g : Aut V) (x : A) : pos g x + neg g x = x := by
  change pos g x + (x - pos g x) = x
  abel

theorem twice (hg : g^2 = 1) (x : A) : g (g x) = x :=
  congrArg (fun a : Aut V => a x) ((pow_two g).symm.trans hg)

theorem fixed (hg : g^2 = 1) (x : A) : g (pos g x) = pos g x := by
  change g ((2:ℂ)⁻¹ • (x + g x)) = (2:ℂ)⁻¹ • (x + g x)
  rw [map_smul,map_add,twice hg,add_comm]

theorem anti (hg : g^2 = 1) (x : A) : g (neg g x) = -(neg g x) := by
  change g (x - (2:ℂ)⁻¹ • (x + g x)) = -(x - (2:ℂ)⁻¹ • (x + g x))
  rw [map_sub,map_smul,map_add,twice hg]; module

theorem pos_eq {x} (h : g x = x) : pos g x = x := by
  change (2:ℂ)⁻¹ • (x + g x) = x
  rw [h]; module

theorem pos_zero {x} (h : g x = -x) : pos g x = 0 := by
  change (2:ℂ)⁻¹ • (x + g x) = 0
  rw [h,add_neg_cancel,smul_zero]

theorem neg_eq {x} (h : g x = -x) : neg g x = x := by
  change x - pos g x = x
  rw [pos_zero h,sub_zero]

theorem pos_grade (g : Aut V) {d x} (h : x ∈ V.grading d) : pos g x ∈ V.grading d :=
  (V.grading d).smul_mem _ ((V.grading d).add_mem h (g.map_grading h))

theorem neg_grade (g : Aut V) {d x} (h : x ∈ V.grading d) : neg g x ∈ V.grading d :=
  (V.grading d).sub_mem h (pos_grade g h)

theorem by_grade (V : VertexOperatorAlgebra A) (P : A → Prop)
    (h : ∀ d x, x ∈ V.grading d → P x)
    (add : ∀ x y, P x → P y → P (x+y)) (x : A) : P x := by
  have m : x ∈ ⨆ i, V.grading i := by rw [V.isInternal.submodule_iSup_eq_top]; trivial
  exact Submodule.iSup_induction V.grading (motive := P) m h
    (h 0 0 (Submodule.zero_mem _)) add

structure Match (g : Aut V) (z : Aut W) where
  f : A ≃ₗ[ℂ] B
  vac : f V.vacuum = W.vacuum
  omega : f V.conformalVector = W.conformalVector
  parity : ∀ x, f (g x) = z (f x)
  acts : ∀ u, g u = u → ∀ n x, f (V.smul u n x) = W.smul (f u) n (f x)

namespace Match
variable (F : Match g z)

theorem vir (n x) : F.f (V.L n x) = W.L n (F.f x) := by
  have t := F.acts _ g.map_omega (n+1) x
  rw [F.omega] at t
  exact t

theorem powers (n : ℤ) (j : ℕ) (x) :
    F.f ((V.L n ^ j) x) = (W.L n ^ j) (F.f x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,F.vir,ih]

theorem grade {d x} (hx : x ∈ V.grading d) : F.f x ∈ W.grading d := by
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,← F.vir,
    V.L_zero_grading _ hx,map_smul]

theorem vacuum_pair (P : InvariantForm V) (Q : InvariantForm W)
    (h : P.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum) (x : A) :
    P.form V.vacuum x = Q.form W.vacuum (F.f x) := by
  refine by_grade V (fun y => P.form V.vacuum y = Q.form W.vacuum (F.f y))
    ?_ (fun a b ha hb => by rw [map_add,map_add,map_add,ha,hb]) x
  intro d y hy
  by_cases e : d = 0
  · subst d
    rw [V.vacuum_grade,Submodule.mem_span_singleton] at hy
    obtain ⟨c,rfl⟩ := hy
    rw [map_smul,map_smul,F.vac,map_smul,h]
  · rw [P.orthogonal_of_ne (Ne.symm e) V.vacuum_mem hy,
      Q.orthogonal_of_ne (Ne.symm e) W.vacuum_mem (F.grade hy)]

theorem adjoint {P : InvariantForm V} {Q : InvariantForm W}
    (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)
    {d u} (hu : u ∈ V.grading d) (n : ℤ) (x y : A) (c : ℂ)
    (rel : ∀ j k, Q.form (F.f x) (W.smul (F.f ((V.L 1 ^ j) u)) k (F.f y)) =
      c * P.form x (V.smul ((V.L 1 ^ j) u) k y)) :
    Q.form (W.smul (F.f u) n (F.f x)) (F.f y) = c * P.form (V.smul u n x) y := by
  rw [hp _ _ hu,hq _ _ (F.grade hu)]
  simp only [← F.powers,rel,smul_eq_mul,Finset.mul_sum]
  simp only [mul_left_comm c]
end Match


def self (g : Aut V) : Match g g :=
  ⟨g.toLinearEquiv,g.map_vacuum,g.map_omega,fun _ => rfl,fun u _ n x => g.map_smul' u n x⟩

theorem invariant {P : InvariantForm V} (hp : P.IsFullyInvariant) (g : Aut V) (x y) :
    P.form (g x) (g y) = P.form x y := by
  have vac (a) : P.form V.vacuum (g a) = P.form V.vacuum a :=
    ((self g).vacuum_pair P P rfl a).symm
  refine by_grade V (fun u => P.form (g u) (g y) = P.form u y) ?_
    (fun a b ha hb => by simp only [map_add,LinearMap.add_apply,ha,hb]) x
  intro d u hu
  have t := (self g).adjoint hp hp hu (-1) V.vacuum y 1 (fun j k => by
    rw [one_mul]
    exact (congrArg (fun v => P.form (g V.vacuum) v)
      (g.map_smul' _ _ _).symm).trans (by rw [g.map_vacuum,vac]))
  rw [(self g).vac,V.smul_vacuum_neg_one,V.smul_vacuum_neg_one,one_mul] at t
  exact t

theorem cross {P : InvariantForm V} (hp : P.IsFullyInvariant)
    {x y} (hx : g x = x) (hy : g y = -y) : P.form x y = 0 := by
  have t := invariant hp g x y
  rw [hx,hy,map_neg] at t
  linear_combination -t / 2

theorem cross' {P : InvariantForm V} (hp : P.IsFullyInvariant)
    {x y} (hx : g x = -x) (hy : g y = y) : P.form x y = 0 := by
  have t := invariant hp g x y
  rw [hx,hy,map_neg,LinearMap.neg_apply] at t
  linear_combination -t / 2

namespace Match
variable (F : Match g z) {P : InvariantForm V} {Q : InvariantForm W}

def agree (P : InvariantForm V) (Q : InvariantForm W) (c : ℂ) : Submodule ℂ A where
  carrier := {x | ∀ y, Q.form (F.f x) (F.f y) = c * P.form x y}
  zero_mem' := fun _ => by simp
  add_mem' := fun hx hy y => by simp only [map_add,LinearMap.add_apply,hx y,hy y,mul_add]
  smul_mem' := fun t x hx y => by
    simp only [map_smul,LinearMap.smul_apply,hx y,smul_eq_mul]; ring

theorem agree_act (hg : g^2 = 1) (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)
    {c x} (hx : x ∈ F.agree P Q c) {u} (hu : g u = u) (n) :
    V.smul u n x ∈ F.agree P Q c := by
  rw [← pos_eq hu]
  refine by_grade V (fun a => V.smul (pos g a) n x ∈ F.agree P Q c) ?_ ?_ u
  · intro d a ha y
    rw [F.acts _ (fixed hg _)]
    apply F.adjoint hp hq (pos_grade _ ha)
    intro j k
    have e : g ((V.L 1 ^ j) (pos g a)) = (V.L 1 ^ j) (pos g a) :=
      ((self g).powers 1 j _).trans (congrArg (fun t => (V.L 1 ^ j) t) (fixed hg a))
    rw [← F.acts _ e]
    exact hx _
  · intro a b ha hb
    rw [map_add,V.smul_add_left]
    exact Submodule.add_mem _ ha hb

theorem agree_fixed (hg : g^2 = 1) (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)
    (norm : P.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    {x} (hx : g x = x) : x ∈ F.agree P Q 1 := by
  have vac : V.vacuum ∈ F.agree P Q 1 := by
    intro y
    rw [F.vac,one_mul,F.vacuum_pair P Q norm]
  simpa only [V.smul_vacuum_neg_one] using F.agree_act hg hp hq vac hx (-1)

end Match
#print axioms Match.agree_fixed
end MonsterRoute.DoubleCover
