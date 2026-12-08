import FirstSector

/-! A nonzero map between two possibly differently labelled phases gives
a pair in their opposite phases whose products with the graph lie in the
prescribed neutral graph. Only the action of neutral states is compared.
The dual vector construction adapts PrimitiveMatch and CyclicRigidity. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {R : VertexOperatorAlgebra C}
  {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}

def FixedCopy.neutral (I : FixedCopy R g) (J : FixedCopy R z) (per : g^n = 1) (pos : 0 < n) :
    Match g z 1 := by
  let f := J.j.f.comp (I.extract per)
  have base (u) : f (I.j.f u) = J.j.f u := by
    have t : I.extract per (I.j.f u) = u := I.j.inj (by
      rw [I.extract_eq,avg_self pos one_ne_zero (fixed.mpr (I.fx u))])
    exact congrArg J.j.f t
  have bij : Set.BijOn f (part g 1) (part z 1) := by
    refine ⟨fun x _ => fixed.mpr (J.fx _),?_,?_⟩
    · intro x hx y hy h
      obtain ⟨u,rfl⟩ := (I.range _).mp (fixed.mp hx)
      obtain ⟨v,rfl⟩ := (I.range _).mp (fixed.mp hy)
      exact congrArg I.j.f (J.j.inj ((base u).symm.trans (h.trans (base v))))
    · intro y hy
      obtain ⟨v,rfl⟩ := (J.range _).mp (fixed.mp hy)
      exact ⟨_,fixed.mpr (I.fx _),base v⟩
  refine ⟨f,?_,?_,?_,bij,bij⟩
  · simpa only [I.j.hom.map_vacuum,J.j.hom.map_vacuum] using base R.vacuum
  · simpa only [I.j.conformal,J.j.conformal] using base R.conformalVector
  · intro x hx i y
    obtain ⟨u,rfl⟩ := (I.range _).mp hx
    rw [base]
    simp only [f,LinearMap.comp_apply,I.extract_act,J.j.hom.map_smul]

structure Transfer (D : Match g z 1) (a b : ℂ) where
  f : A →ₗ[ℂ] B
  acts : ∀ x, g x = x → ∀ i y, f (V.smul x i y) = W.smul (D.f x) i (f y)
  into : ∀ x ∈ part g a, f x ∈ part z b
  live : ∃ x ∈ part g a, f x ≠ 0

namespace Transfer
variable {D : Match g z 1} (T : Transfer D a b)
theorem vir (i x) : T.f (V.L i x) = W.L i (T.f x) := by
  change T.f (V.smul V.conformalVector _ x) = W.smul W.conformalVector _ _
  rw [T.acts _ g.map_omega,D.om]

theorem powers (i : ℤ) (j : ℕ) (x) : T.f ((V.L i ^ j) x) = (W.L i ^ j) (T.f x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,T.vir,ih]

theorem grade {d x} (h : x ∈ V.grading d) : T.f x ∈ W.grading d := by
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,← T.vir,V.L_zero_grading _ h,map_smul]

theorem on_right {x} (hx : g x = x) (u i) :
    T.f (V.smul u i x) = W.smul (T.f u) i (D.f x) := by
  rw [V.skew_mode,W.skew_mode,map_finsum T.f (skew_support_finite V u x _)]
  apply finsum_congr
  intro j
  rw [map_smul,map_smul,V.T_eq_Lneg1,W.T_eq_Lneg1,T.powers,
    Y_apply_eq_smul,Y_apply_eq_smul,T.acts _ hx]

variable {F : InvariantForm V} {Q : InvariantForm W}

theorem dual (c : Cycle g z n) (nz : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1) (rb : b^n = 1)
    (inv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant)
    (rad : F.leftRadical = ⊥) (rq : Q.leftRadical = ⊥) :
    ∃ y ∈ part g a⁻¹, ∃ w ∈ part z b⁻¹, y ≠ 0 ∧ w ≠ 0 ∧
      ∀ x ∈ part g a, F.form y x = Q.form w (T.f x) := by
  have ex : ∃ d x, x ∈ V.grading d ∧ x ∈ part g a ∧ T.f x ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx,ne⟩ := T.live
    exact ne (by_part c.pos c.per nz ra (fun y => T.f y = 0) h
      (fun _ _ p q => by rw [map_add,p,q,add_zero]) hx)
  obtain ⟨d,x,hx,px,nf⟩ := ex
  let v : W.grading d := ⟨_,T.grade hx⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (show v ≠ 0 from fun e => nf (congrArg Subtype.val e))
  obtain ⟨w,hw,kw⟩ := represent rq d l
  obtain ⟨y,hy,ky⟩ := represent rad d ((Q.form w).comp (T.f.comp (V.grading d).subtype))
  have rel (u) : F.form y u = Q.form w (T.f u) := by
    apply DoubleCover.by_grade V (fun t => F.form y t = Q.form w (T.f t)) _
      (fun _ _ p q => by rw [map_add,map_add,map_add,p,q])
    intro i t ht
    by_cases e : d = i
    · subst i
      exact ky ⟨t,ht⟩
    rw [F.orthogonal_of_ne e hy ht,Q.orthogonal_of_ne e hw (T.grade ht)]
  have one : Q.form w (T.f x) = 1 := (kw v).trans hl
  have r : (a⁻¹)^n = 1 := by rw [inv_pow,ra,inv_one]
  refine ⟨_,avg_mem c.per (inv_ne_zero nz) r y,_,avg_mem c.per' (inv_ne_zero nb) (show (b⁻¹)^n = 1 by rw [inv_pow,rb,inv_one]) w,?_,?_,?_⟩
  · intro e
    have t := avg_pair inv c.pos px y
    rw [e,map_zero,LinearMap.zero_apply,rel,one] at t
    exact zero_ne_one t
  · intro e
    have t := avg_pair iq c.pos (T.into _ px) w
    rw [e,map_zero,LinearMap.zero_apply,one] at t
    exact zero_ne_one t
  · intro u hu
    rw [avg_pair inv c.pos hu,avg_pair iq c.pos (T.into _ hu),rel]

theorem opposite (c : Cycle g z n) (nz : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1)
    (inv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    {y w} (hy : y ∈ part g a⁻¹) (hw : w ∈ part z b⁻¹)
    (agree : ∀ v ∈ part g a, F.form y v = Q.form w (T.f v))
    {x} (hx : x ∈ part g a) (i) : D.f (V.smul x i y) = W.smul (T.f x) i w := by
  have h := multiply hx hy i
  have k := multiply (T.into _ hx) hw i
  rw [mul_inv_cancel₀ nz] at h
  rw [mul_inv_cancel₀ nb] at k
  apply sub_eq_zero.mp
  apply detect_fixed iq rq c.pos c.per' ((part z 1).sub_mem (D.base.1 h) k)
  intro t ht
  obtain ⟨u,hu,rfl⟩ := D.base.2.2 ht
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,← D.fixed_pair c inv iq norm h]
  refine by_part c.pos c.per nz ra
    (fun v => F.form (V.smul v i y) u = Q.form (W.smul (T.f v) i w) (D.f u)) ?_
    (fun _ _ p q => by simp only [map_add,V.smul_add_left,W.smul_add_left,LinearMap.add_apply,p,q]) hx
  intro d v hv pv
  rw [inv _ _ hv,iq _ _ (T.grade hv)]
  have eq (j k) : F.form y (V.smul ((V.L 1 ^ j) v) k u) =
      Q.form w (W.smul ((W.L 1 ^ j) (T.f v)) k (D.f u)) := by
    have t := multiply (Match.vir_phase pv j) hu k
    rw [mul_one] at t
    rw [agree _ t,T.on_right (fixed.mp hu),T.powers]
  simp only [eq]

end Transfer
#print axioms Transfer.opposite
end MonsterRoute.Products
