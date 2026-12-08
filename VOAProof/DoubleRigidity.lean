import OddProduct

/-! Rigidity of a simple self-dual extension with an involution. Once the
two sectors match as modules for the fixed algebra, a single change of
scale on the odd sector identifies every product. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}

def scale (g : Aut V) (t : ℂ) : A →ₗ[ℂ] A := pos g + t • neg g

theorem scale_even (t : ℂ) {x} (h : g x = x) : scale g t x = x := by
  change pos g x + t • (x - pos g x) = x
  rw [pos_eq h,sub_self,smul_zero,add_zero]

theorem scale_odd (t : ℂ) {x} (h : g x = -x) : scale g t x = t • x := by
  change pos g x + t • neg g x = _
  rw [pos_zero h,neg_eq h,zero_add]

theorem scale_inverse (hg : g^2 = 1) {s t : ℂ} (h : s*t = 1) (x) :
    scale g s (scale g t x) = x := by
  change scale g s (pos g x + t • neg g x) = x
  rw [map_add,scale_even _ (fixed hg _),map_smul,scale_odd _ (anti hg _),
    smul_smul,mul_comm,h,one_smul,split]

theorem scale_bijective (hg : g^2 = 1) {t : ℂ} (ht : t ≠ 0) :
    Function.Bijective (scale g t) :=
  ⟨Function.LeftInverse.injective (scale_inverse hg (inv_mul_cancel₀ ht)),
    Function.RightInverse.surjective (scale_inverse hg (mul_inv_cancel₀ ht))⟩

theorem normalized_of_self (vac : V.vacuum ≠ 0) (sd : V.SelfDual) :
    ∃ P : InvariantForm V, P.IsFullyInvariant ∧ P.leftRadical = ⊥ ∧
      P.form V.vacuum V.vacuum = 1 := by
  obtain ⟨P,hp,rp⟩ := sd
  have nz := form_vacuum_ne_zero_of_leftRadical_eq_bot vac rp
  let a := (P.form V.vacuum V.vacuum)⁻¹
  refine ⟨P.scale a,hp.scale a,?_,by rw [InvariantForm.scale_form_apply,smul_eq_mul]; exact inv_mul_cancel₀ nz⟩
  apply eq_bot_iff.mpr
  intro x hx
  rw [← rp,InvariantForm.mem_leftRadical]
  rw [InvariantForm.mem_leftRadical] at hx
  apply LinearMap.ext
  intro y
  have e := LinearMap.congr_fun hx y
  rw [InvariantForm.scale_form_apply,LinearMap.zero_apply,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero nz)

theorem normalized (sr : StronglyRational V) :
    ∃ P : InvariantForm V, P.IsFullyInvariant ∧ P.leftRadical = ⊥ ∧
      P.form V.vacuum V.vacuum = 1 :=
  normalized_of_self sr.toStronglyFinite.vacuum_ne_zero sr.selfDual

namespace Match
variable (F : Match g z)

theorem multiply (hg : g^2 = 1) {c t : ℂ} (ht : t^2 * c = 1)
    (odd : ∀ u x, g u = -u → g x = -x → ∀ n,
      W.smul (F.f u) n (F.f x) = c • F.f (V.smul u n x)) (u n x) :
    F.f (scale g t (V.smul u n x)) =
      W.smul (F.f (scale g t u)) n (F.f (scale g t x)) := by
  have ee (a b) (ha : g a = a) (hb : g b = b) :
      F.f (scale g t (V.smul a n b)) =
        W.smul (F.f (scale g t a)) n (F.f (scale g t b)) := by
    rw [scale_even _ (show g (V.smul a n b) = _ by rw [g.map_smul',ha,hb]),
      scale_even _ ha,scale_even _ hb,F.acts _ ha]
  have eo (a b) (ha : g a = a) (hb : g b = -b) :
      F.f (scale g t (V.smul a n b)) =
        W.smul (F.f (scale g t a)) n (F.f (scale g t b)) := by
    rw [scale_odd _ (even_odd ha hb n),scale_even _ ha,scale_odd _ hb,
      map_smul,map_smul,W.smul_smul_right,F.acts _ ha]
  have oe (a b) (ha : g a = -a) (hb : g b = b) :
      F.f (scale g t (V.smul a n b)) =
        W.smul (F.f (scale g t a)) n (F.f (scale g t b)) := by
    rw [scale_odd _ (odd_even ha hb n),scale_odd _ ha,scale_even _ hb,
      map_smul,map_smul,W.smul_smul_left,F.on_right hb]
  have oo (a b) (ha : g a = -a) (hb : g b = -b) :
      F.f (scale g t (V.smul a n b)) =
        W.smul (F.f (scale g t a)) n (F.f (scale g t b)) := by
    rw [scale_even _ (odd_odd ha hb n),scale_odd _ ha,scale_odd _ hb,
      map_smul,map_smul,W.smul_smul_left,W.smul_smul_right,odd _ _ ha hb,
      smul_smul,smul_smul,← pow_two,ht,one_smul]
  rw [← split g u,← split g x]
  simp only [V.smul_add_left,V.smul_add_right,map_add,W.smul_add_left,W.smul_add_right,
    ee _ _ (fixed hg _) (fixed hg _),eo _ _ (fixed hg _) (anti hg _),
    oe _ _ (anti hg _) (fixed hg _),oo _ _ (anti hg _) (anti hg _)]

include F in
theorem rigid (v : StronglyRational V) (w : StronglyRational W)
    (hg : g^2 = 1) (ne : g ≠ 1) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧ ∀ x, g x = x → j.f x = F.f x := by
  obtain ⟨P,hp,rp,np⟩ := normalized v
  obtain ⟨Q,hq,rq,nq⟩ := normalized w
  obtain ⟨c,nz,hc⟩ := F.odd_scalar v.simple hg ne hp hq rp rq
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0 < 2 by decide)
  have sq : t^2*c = 1 := by rw [ht,inv_mul_cancel₀ nz]
  have nt : t ≠ 0 := fun h => by simp [h] at sq
  have bij : Function.Bijective (F.f.toLinearMap.comp (scale g t)) :=
    F.f.bijective.comp (scale_bijective hg nt)
  have fixed_map (x) (h : g x = x) : F.f (scale g t x) = F.f x := by rw [scale_even _ h]
  refine ⟨⟨_,bij.1,⟨(fixed_map _ g.map_vacuum).trans F.vac,?_⟩,
    (fixed_map _ g.map_omega).trans F.omega⟩,bij,fixed_map⟩
  exact F.multiply hg sq (fun _ _ hu hx n => F.odd_product hg hp hq rq (np.trans nq.symm) hc hu hx n)

end Match
#print axioms Match.rigid
#check Match.rigid
end MonsterRoute.DoubleCover
