import OddPair

/-! Test an odd-odd product against even states. Skew symmetry lets
the even state act first, and the comparison of invariant forms supplies
one common scalar for every mode of every pair. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}

theorem parity_product {u x} {s t : ℂ} (hu : g u = s • u) (hx : g x = t • x) (n) :
    g (V.smul u n x) = (s*t) • V.smul u n x := by
  rw [g.map_smul',hu,hx,V.smul_smul_left,V.smul_smul_right,mul_smul]

theorem odd_odd {u x} (hu : g u = -u) (hx : g x = -x) (n) :
    g (V.smul u n x) = V.smul u n x := by
  simpa using parity_product (hu.trans (neg_one_smul ℂ _).symm)
    (hx.trans (neg_one_smul ℂ _).symm) n

theorem even_odd {u x} (hu : g u = u) (hx : g x = -x) (n) :
    g (V.smul u n x) = -(V.smul u n x) := by
  simpa using parity_product (hu.trans (one_smul ℂ _).symm)
    (hx.trans (neg_one_smul ℂ _).symm) n

theorem odd_even {u x} (hu : g u = -u) (hx : g x = x) (n) :
    g (V.smul u n x) = -(V.smul u n x) := by
  simpa using parity_product (hu.trans (neg_one_smul ℂ _).symm)
    (hx.trans (one_smul ℂ _).symm) n

namespace Match
variable (F : Match g z) {P : InvariantForm V} {Q : InvariantForm W}

theorem on_right {x} (hx : g x = x) (u n) :
    F.f (V.smul u n x) = W.smul (F.f u) n (F.f x) := by
  rw [V.skew_mode,W.skew_mode,map_finsum F.f (skew_support_finite V u x _)]
  apply finsum_congr
  intro j
  rw [map_smul,map_smul,V.T_eq_Lneg1,W.T_eq_Lneg1,F.powers,
    Y_apply_eq_smul,Y_apply_eq_smul,F.acts _ hx]

theorem odd_product (hg : g^2 = 1) (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)
    (rq : Q.leftRadical = ⊥)
    (norm : P.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    {c} (odd : ∀ x, g x = -x → x ∈ F.agree P Q c)
    {u x} (hu : g u = -u) (hx : g x = -x) (n) :
    W.smul (F.f u) n (F.f x) = c • F.f (V.smul u n x) := by
  have step (a : A) (ha : g a = -a) (d) (hd : a ∈ V.grading d) :
      W.smul (F.f a) n (F.f x) = c • F.f (V.smul a n x) := by
    apply sub_eq_zero.mp
    rw [← Submodule.mem_bot (R := ℂ),← rq,InvariantForm.mem_leftRadical]
    apply LinearMap.ext
    intro b
    obtain ⟨y,rfl⟩ := F.f.surjective b
    rw [map_sub,LinearMap.sub_apply,LinearMap.zero_apply,sub_eq_zero,map_smul,
      LinearMap.smul_apply,smul_eq_mul,F.agree_fixed hg hp hq norm (odd_odd ha hx n) y,one_mul]
    have even (t) (ht : g t = t) :
        Q.form (W.smul (F.f a) n (F.f x)) (F.f t) = c * P.form (V.smul a n x) t := by
      apply F.adjoint hp hq hd
      intro j k
      rw [← F.on_right ht]
      exact odd _ hx _
    rw [← split g y,map_add,map_add,map_add,even _ (fixed hg _),
      cross hq (odd_odd (F.odd_image ha) (F.odd_image hx) n) (F.odd_image (anti hg y)),
      cross hp (odd_odd ha hx n) (anti hg y),add_zero,add_zero]
  rw [← neg_eq hu]
  refine by_grade V (fun a => W.smul (F.f (neg g a)) n (F.f x) =
    c • F.f (V.smul (neg g a) n x)) (fun d a h => step _ (anti hg a) d (neg_grade g h)) ?_ u
  intro a b ha hb
  rw [map_add,map_add,W.smul_add_left,V.smul_add_left,map_add,smul_add,ha,hb]

end Match
#print axioms Match.odd_product
end MonsterRoute.DoubleCover
