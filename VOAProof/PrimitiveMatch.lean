import PairedRigidity
import DoubleRigidity

/-! Comparison data on the fixed algebra and one generating phase.
The linear map may be zero on every other phase. -/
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

open Module

structure Match (g : Aut V) (z : Aut W) (a : ℂ) where
  f : A →ₗ[ℂ] B
  vac : f V.vacuum = W.vacuum
  om : f V.conformalVector = W.conformalVector
  acts : ∀ x, g x = x → ∀ i y, f (V.smul x i y) = W.smul (f x) i (f y)
  base : Set.BijOn f (part g 1) (part z 1)
  gen : Set.BijOn f (part g a) (part z a)

theorem avg_grade {d x} (h : x ∈ V.grading d) (g : Aut V) (n a) :
    avg g n a x ∈ V.grading d := by
  rw [avg_val]
  exact (V.grading d).smul_mem _ ((V.grading d).sum_mem fun i _ =>
    (V.grading d).smul_mem _ ((g^i).map_grading h))

theorem by_part (pos : 0 < n) (per : g^n = 1) (nz : a ≠ 0) (root : a^n = 1)
    (R : A → Prop) (hom : ∀ d x, x ∈ V.grading d → x ∈ part g a → R x)
    (add : ∀ x y, R x → R y → R (x+y)) {x} (hx : x ∈ part g a) : R x := by
  rw [← avg_self pos nz hx]
  exact DoubleCover.by_grade V (fun y => R (avg g n a y))
    (fun d y h => hom d _ (avg_grade h _ _ _) (avg_mem per nz root _))
    (fun u v h k => by rw [map_add]; exact add _ _ h k) x

theorem avg_pair {F : InvariantForm V} (inv : F.IsFullyInvariant)
    (pos : 0 < n) {x} (hx : x ∈ part g a) (y) :
    F.form (avg g n a⁻¹ y) x = F.form y x := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have e (i : ℕ) : a^i * F.form ((g^i) y) x = F.form y x := by
    have t := DoubleCover.invariant inv (g^i) y x
    rwa [power hx,map_smul,smul_eq_mul] at t
  simp only [avg_val,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
    smul_eq_mul,inv_pow,inv_inv,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,inv_mul_cancel_left₀ nn]

theorem detect_fixed {F : InvariantForm V} (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pos : 0 < n) (per : g^n = 1) {x} (hx : x ∈ part g 1)
    (test : ∀ y ∈ part g 1, F.form x y = 0) : x = 0 := by
  have t : x ∈ F.leftRadical := by
    rw [InvariantForm.mem_leftRadical]
    apply LinearMap.ext
    intro y
    have e (i : ℕ) : F.form x ((g^i) y) = F.form x y := by
      simpa only [power hx,one_pow,one_smul] using DoubleCover.invariant inv (g^i) x y
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have p := test _ (avg_mem per one_ne_zero (one_pow n) y)
    simpa only [avg_val,map_smul,map_sum,e,one_pow,inv_one,one_smul,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ nn,LinearMap.zero_apply] using p
  rwa [rad,Submodule.mem_bot] at t

theorem represent {F : InvariantForm V} (rad : F.leftRadical = ⊥) (d : ℤ)
    (l : Dual ℂ (V.grading d)) :
    ∃ y ∈ V.grading d, ∀ x : V.grading d, F.form y x.val = l x := by
  let _ := V.finrank d
  let r := (V.grading d).subtype
  let p := F.form.compl₁₂ r r
  have inj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    have t : y.val ∈ F.leftRadical := by
      rw [InvariantForm.mem_leftRadical]
      apply LinearMap.ext
      intro x
      change F.form y.val x = 0
      apply DoubleCover.by_grade V (fun v => F.form y.val v = 0) _ (fun u v h k => by rw [map_add,h,k,add_zero])
      intro i u hu
      by_cases e : d = i
      · subst i
        exact LinearMap.congr_fun hy ⟨u,hu⟩
      exact F.orthogonal_of_ne e y.property hu
    rw [rad,Submodule.mem_bot] at t
    exact Subtype.ext t
  obtain ⟨y,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := V.grading d)).symm).mp inj l
  exact ⟨_,y.property,fun x => LinearMap.congr_fun e x⟩

namespace Match
variable (D : Match g z a)
theorem vir (i x) : D.f (V.L i x) = W.L i (D.f x) := by
  change D.f (V.smul V.conformalVector _ x) = W.smul W.conformalVector _ _
  rw [D.acts _ g.map_omega,D.om]

theorem powers (i : ℤ) (j : ℕ) (x) : D.f ((V.L i ^ j) x) = (W.L i ^ j) (D.f x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,D.vir,ih]

theorem grade {d x} (h : x ∈ V.grading d) : D.f x ∈ W.grading d := by
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,← D.vir,V.L_zero_grading _ h,map_smul]

theorem on_right {x} (hx : g x = x) (u i) :
    D.f (V.smul u i x) = W.smul (D.f u) i (D.f x) := by
  rw [V.skew_mode,W.skew_mode,map_finsum D.f (skew_support_finite V u x _)]
  apply finsum_congr
  intro j
  rw [map_smul,map_smul,V.T_eq_Lneg1,W.T_eq_Lneg1,D.powers,
    Y_apply_eq_smul,Y_apply_eq_smul,D.acts _ hx]

theorem dual_seed (c : Cycle g z n) (pr : IsPrimitiveRoot a n)
    (occupied : ∃ x ∈ part g a, x ≠ 0)
    {F : InvariantForm V} {Q : InvariantForm W} (inv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant)
    (rad : F.leftRadical = ⊥) (rq : Q.leftRadical = ⊥) :
    ∃ y ∈ part g a⁻¹, ∃ w ∈ part z a⁻¹, y ≠ 0 ∧ w ≠ 0 ∧
      ∀ x ∈ part g a, F.form y x = Q.form w (D.f x) := by
  have nz := pr.ne_zero c.pos.ne'
  have ex : ∃ d x, x ∈ V.grading d ∧ x ∈ part g a ∧ x ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx,ne⟩ := occupied
    exact ne (by_part c.pos c.per nz pr.pow_eq_one (fun y => y = 0) h
      (fun _ _ p q => by rw [p,q,add_zero]) hx)
  obtain ⟨d,x,hx,px,ne⟩ := ex
  have nf : D.f x ≠ 0 := fun e => ne (D.gen.2.1 px (Submodule.zero_mem _) (e.trans (map_zero D.f).symm))
  let v : W.grading d := ⟨_,D.grade hx⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (show v ≠ 0 from fun e => nf (congrArg Subtype.val e))
  obtain ⟨w,hw,kw⟩ := represent rq d l
  obtain ⟨y,hy,ky⟩ := represent rad d ((Q.form w).comp (D.f.comp (V.grading d).subtype))
  have rel (u) : F.form y u = Q.form w (D.f u) := by
    apply DoubleCover.by_grade V (fun t => F.form y t = Q.form w (D.f t)) _
      (fun _ _ p q => by rw [map_add,map_add,map_add,p,q])
    intro i t ht
    by_cases e : d = i
    · subst i
      exact ky ⟨t,ht⟩
    rw [F.orthogonal_of_ne e hy ht,Q.orthogonal_of_ne e hw (D.grade ht)]
  have one : Q.form w (D.f x) = 1 := (kw v).trans hl
  have r : (a⁻¹)^n = 1 := by rw [inv_pow,pr.pow_eq_one,inv_one]
  refine ⟨_,avg_mem c.per (inv_ne_zero nz) r y,_,avg_mem c.per' (inv_ne_zero nz) r w,?_,?_,?_⟩
  · intro e
    have t := avg_pair inv c.pos px y
    rw [e,map_zero,LinearMap.zero_apply,rel,one] at t
    exact zero_ne_one t
  · intro e
    have t := avg_pair iq c.pos (D.gen.1 px) w
    rw [e,map_zero,LinearMap.zero_apply,one] at t
    exact zero_ne_one t
  · intro u hu
    rw [avg_pair inv c.pos hu,avg_pair iq c.pos (D.gen.1 hu),rel]
end Match
#print axioms Match.dual_seed
end MonsterRoute.Products
