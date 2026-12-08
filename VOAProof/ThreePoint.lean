import ChargedSectors
import PrimitiveMatch
import SectorGap

/-! Transpose the actual horizontal action into the missing direction.
These three-point tensors separate every pair of nonzero inputs.
We do not assert the change-of-coordinate or sewing identities for fields. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}

/-- A nonzero vector of one phase pairs with the inverse phase. -/
theorem dual_phase {Q : InvariantForm W} (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pos : 0 < n) (per : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {y} (hy : y ∈ part z b⁻¹) (ny : y ≠ 0) :
    ∃ w ∈ part z b, Q.form y w ≠ 0 := by
  by_contra! no
  apply ny
  have rad : y ∈ Q.leftRadical := by
    rw [InvariantForm.mem_leftRadical]
    apply LinearMap.ext
    intro w
    have t := no _ (avg_mem per nb rb w)
    have eq (j : ℕ) : (b^j)⁻¹ * Q.form y ((z^j) w) = Q.form y w := by
      simpa only [power hy,inv_pow,map_smul,LinearMap.smul_apply,smul_eq_mul] using
        DoubleCover.invariant iq (z^j) y w
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    simpa only [avg_val,map_smul,map_sum,smul_eq_mul,eq,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,inv_mul_cancel_left₀ nn,LinearMap.zero_apply] using t
  rwa [rq,Submodule.mem_bot] at rad

private theorem dualize {F : InvariantForm V} (rad : F.leftRadical = ⊥) (d : ℤ) :
    ∃ L : Dual ℂ (V.grading d) →ₗ[ℂ] V.grading d,
      ∀ f (u : V.grading d), F.form (L f).val u.val = f u := by
  let := V.finrank d
  let j := (V.grading d).subtype
  let p := F.form.compl₁₂ j j
  have sur : Function.Surjective p := by
    intro f
    obtain ⟨y,hy,eq⟩ := represent rad d f
    exact ⟨⟨y,hy⟩,LinearMap.ext eq⟩
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := V.grading d)).symm).mpr sur
  let E := LinearEquiv.ofBijective p ⟨bij,sur⟩
  exact ⟨E.symm.toLinearMap,fun f u => LinearMap.congr_fun (E.apply_symm_apply f) u⟩

variable {s : Sample (g^i) n} {r : End ℂ s.carrier}

private def readThree (Q : InvariantForm W) (back : s.carrier →ₗ[ℂ] B) (k d : ℤ)
    (y : B) (x : s.carrier) : Dual ℂ (V.grading d) where
  toFun u := Q.form y (back (s.twist.YM u.val k x))
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- Rotate the three legs using the two invariant forms. For a phase-a
input x in row i and inverse-row input y, the output belongs to ordinary
phase a. The equality is tested on its full opposite phase at weight d. -/
theorem rotate_three {F : InvariantForm V} (inv : F.IsFullyInvariant)
    (rad : F.leftRadical = ⊥) (Q : InvariantForm W) (back : s.carrier →ₗ[ℂ] B)
    (pos : 0 < n) (per : g^n = 1) (na : a ≠ 0) (ra : a^n = 1) (k d : ℤ) :
    ∃ T : B →ₗ[ℂ] s.carrier →ₗ[ℂ] A, ∀ y x,
      T y x ∈ V.grading d ∧ T y x ∈ part g a ∧
      ∀ u ∈ V.grading d, u ∈ part g a⁻¹ →
        F.form (T y x) u = Q.form y (back (s.twist.YM u k x)) := by
  obtain ⟨L,hL⟩ := dualize rad d
  let R : B →ₗ[ℂ] s.carrier →ₗ[ℂ] Dual ℂ (V.grading d) :=
    LinearMap.mk₂ ℂ (readThree Q back k d)
      (by intros; apply LinearMap.ext; intro; simp [readThree])
      (by intros; apply LinearMap.ext; intro; simp [readThree])
      (by intros; apply LinearMap.ext; intro; simp [readThree])
      (by intros; apply LinearMap.ext; intro; simp [readThree])
  let J := (avg g n a).comp ((V.grading d).subtype.comp L)
  refine ⟨LinearMap.mk₂ ℂ (fun y x => J (R y x))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp),fun y x =>
    ⟨avg_grade (L (R y x)).property _ _ _,avg_mem per na ra _,fun u hu au => ?_⟩⟩
  have t := avg_pair inv pos au (L (R y x)).val
  rw [inv_inv] at t
  exact t.trans (hL (R y x) ⟨u,hu⟩)

/-- Every nonzero pair has a nonzero coefficient. Only on column zero
does back enter the assertion, where it is forced by the actual edge. -/
theorem three_live {Q : InvariantForm W} (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pos : 0 < n) (per : g^n = 1) (pz : z^n = 1)
    (na : a ≠ 0) (ra : a^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (act : Implements s r) (P : B →ₗ[ℂ] s.carrier) (back : s.carrier →ₗ[ℂ] B)
    (fix : ∀ w ∈ part z b, r (P w) = P w)
    (left : ∀ w ∈ part z b, back (P w) = w)
    {x y} (hx : r x = a • x) (nx : x ≠ 0) (hy : y ∈ part z b⁻¹) (ny : y ≠ 0) :
    ∃ (k d : ℤ) (u : A), u ∈ V.grading d ∧ u ∈ part g a⁻¹ ∧ Q.form y (back (s.twist.YM u k x)) ≠ 0 := by
  obtain ⟨w,hw,nz⟩ := dual_phase iq rq pos pz nb rb hy ny
  have ri : (a⁻¹)^n = 1 := by rw [inv_pow,ra,inv_one]
  by_contra! no
  have sub : r.eigenspace (a⁻¹*a) ≤ ((Q.form y).comp back).ker := by
    apply phase_modes s r pos per act (inv_ne_zero na) na ri hx nx
    intro u hu k
    apply by_part pos per (inv_ne_zero na) ri
      (fun v => Q.form y (back (s.twist.YM v k x)) = 0) _ _ hu
    · exact fun d v dv av => no k d v dv av
    · intro v t hv ht
      simp [hv,ht]
  have e := LinearMap.mem_ker.mp (sub (End.mem_eigenspace_iff.mpr
    (show r (P w) = (a⁻¹*a) • P w by rw [inv_mul_cancel₀ na,one_smul,fix w hw])))
  exact nz (by simpa [left w hw] using e)


/-- The inverse map is only used on column zero. -/
theorem into_column (row : Row s r) (na : a ≠ 0) {x u}
    (hx : r x = a • x) (hu : u ∈ part g a⁻¹) (k : ℤ) :
    r (s.twist.YM u k x) = s.twist.YM u k x := by
  rw [row.lift.act,mem.mp hu,hx]
  simp [smul_smul,na]

/-- Nondegeneracy still holds after restricting both weight and phase. -/
theorem detect_three {F : InvariantForm V} (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pos : 0 < n) (per : g^n = 1) (na : a ≠ 0) (ra : a^n = 1)
    {d v} (dv : v ∈ V.grading d) (av : v ∈ part g a)
    (test : ∀ u ∈ V.grading d, u ∈ part g a⁻¹ → F.form v u = 0) : v = 0 := by
  by_contra nv
  have av' : v ∈ part g (a⁻¹)⁻¹ := by rwa [inv_inv]
  have ri : (a⁻¹)^n = 1 := by rw [inv_pow,ra,inv_one]
  obtain ⟨u,au,live⟩ := dual_phase inv rad pos per (inv_ne_zero na) ri av' nv
  apply live
  apply by_part pos per (inv_ne_zero na) ri (fun u => F.form v u = 0) _ _ au
  · intro m w mw aw
    by_cases h : d = m
    · subst m; exact test _ mw aw
    exact F.orthogonal_of_ne h dv mw
  · intro x y h j
    rw [map_add,h,j,add_zero]


private theorem L_phase (l : ℤ) {v} (hv : v ∈ part g a) :
    V.L l v ∈ part g a := by
  apply mem.mpr
  change g (V.smul V.conformalVector (l+1) v) = a • V.smul V.conformalVector (l+1) v
  rw [g.map_smul',g.map_omega,mem.mp hv,PreVertexAlgebra.smul_smul_right]

private theorem L_grade (l : ℤ) {v d} (hv : v ∈ V.grading d) :
    V.L l v ∈ V.grading (d-l) := by
  have t := V.smul_mem_grading V.conformal_mem hv (l+1)
  rwa [show 2+d-(l+1)-1 = d-l by omega] at t

/-- Translation at the ordinary insertion becomes an exact lowering
recursion at the output. This holds before any sewing is attempted. -/
theorem three_ward {F : InvariantForm V} {Q : InvariantForm W} (inv : F.IsFullyInvariant)
    (rad : F.leftRadical = ⊥) (pos : 0 < n) (per : g^n = 1) (na : a ≠ 0) (ra : a^n = 1)
    {back : s.carrier →ₗ[ℂ] B} {y : B} {x : s.carrier} {k d : ℤ} {v w : A}
    (hv : v ∈ V.grading d ∧ v ∈ part g a ∧ ∀ u ∈ V.grading d, u ∈ part g a⁻¹ →
      F.form v u = Q.form y (back (s.twist.YM u k x)))
    (hw : w ∈ V.grading (d-1) ∧ w ∈ part g a ∧ ∀ u ∈ V.grading (d-1), u ∈ part g a⁻¹ →
      F.form w u = Q.form y (back (s.twist.YM u (k-n) x))) :
    V.L 1 v = -((k:ℂ)/n) • w := by
  apply sub_eq_zero.mp
  apply detect_three inv rad pos per na ra
    ((V.grading (d-1)).sub_mem (L_grade 1 hv.1) ((V.grading (d-1)).smul_mem _ hw.1))
    ((part g a).sub_mem (L_phase 1 hv.2.1) ((part g a).smul_mem _ hw.2.1))
  intro u du au
  have t := L_grade (-1) du
  rw [show d-1-(-1) = d by omega] at t
  rw [map_sub,LinearMap.sub_apply,F.virasoro_adj,hv.2.2 _ t (L_phase _ au),
    ← V.T_eq_Lneg1,translate_all s.twist pos (by rw [pow_right_comm,per,one_pow]),
    map_smul,map_smul,map_smul,LinearMap.smul_apply,hw.2.2 _ du au,sub_self]

/-- At Fricke weight the numerator in output degree d is (d-m)n-1.
It never vanishes. Consequently every coefficient above a nonzero
one is itself nonzero. -/
theorem fricke_tail (hn : 1 < n) (m : ℤ) (f : ℤ → ℤ → A)
    (ward : ∀ k d, V.L 1 (f k d) = -((k:ℂ)/n) • f (k-n) (d-1))
    {d : ℤ} (live : f ((d-m)*n-1) d ≠ 0) (t : ℤ) (ge : d ≤ t) :
    f ((t-m)*n-1) t ≠ 0 := by
  induction t,ge using Int.leInduction with
  | base => exact live
  | succ j _ ih =>
    let k := (j+1-m)*(n:ℤ)-1
    have nz : k ≠ 0 := by
      intro e
      have div : (n:ℤ) ∣ 1 := ⟨j+1-m,by unfold k at e; rw [mul_comm]; omega⟩
      have h : n ∣ 1 := by exact_mod_cast div
      have := Nat.eq_one_of_dvd_one h
      omega
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have nk : (k:ℂ) ≠ 0 := by exact_mod_cast nz
    have w := ward k (j+1)
    rw [show k-n = (j-m)*n-1 by unfold k; ring,add_sub_cancel_right] at w
    intro zero
    exact smul_ne_zero (neg_ne_zero.mpr (div_ne_zero nk nn)) ih
      (w.symm.trans (congrArg (V.L 1) zero |>.trans (map_zero _)))

#print axioms three_ward
#print axioms fricke_tail

/-- The defining matrix elements refer only to the actual projection P.
No choice of a linear splitting away from its phase is visible. -/
def Rotates (F : InvariantForm V) (Q : InvariantForm W)
    (s : Sample (g^i) n) (P : B →ₗ[ℂ] s.carrier) (z : Aut W)
    (a b : ℂ) (x : s.carrier) (y : B) (k d : ℤ) (v : A) : Prop :=
  v ∈ V.grading d ∧ v ∈ part g a ∧
  ∀ u ∈ V.grading d, u ∈ part g a⁻¹ → ∀ w ∈ part z b,
    P w = s.twist.YM u k x → F.form v u = Q.form y w

/-- Simultaneous three-point coefficients for one entire twist row.
They are bilinear, uniquely specified, separate every nonzero pair,
and obey the exact degree selection rule. -/
def ThreePoints (F : InvariantForm V) (Q : InvariantForm W)
    (s : Sample (g^i) n) (r : End ℂ s.carrier) (P : B →ₗ[ℂ] s.carrier)
    (z : Aut W) (b : ℂ) : Prop :=
  ∀ a : ℂ, a ≠ 0 → a^n = 1 →
    ∃ T : ℤ → ℤ → B →ₗ[ℂ] s.carrier →ₗ[ℂ] A,
      ∀ y ∈ part z b⁻¹, ∀ x, r x = a • x →
        (∀ k d, V.L 1 (T k d y x) = -((k:ℂ)/n) • T (k-n) (d-1) y x) ∧
        (∀ k d v, Rotates F Q s P z a b x y k d v ↔ v = T k d y x) ∧
        (x ≠ 0 → y ≠ 0 → ∃ k d, T k d y x ≠ 0) ∧
        ∀ h m, x ∈ s.twist.weight h → y ∈ W.grading m → ∀ k d,
          T k d y x ≠ 0 → h + d - (k:ℂ)/n - 1 = m

theorem three_points {F : InvariantForm V} {Q : InvariantForm W} (inv : F.IsFullyInvariant)
    (rad : F.leftRadical = ⊥) (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    {e : ExtendsFixed g W} {P : B →ₗ[ℂ] s.carrier}
    (pos : 0 < n) (per : g^n = 1) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (act : ∀ u j x, P (W.smul (e.f u) j x) = s.twist.YM u.val ((n:ℤ)*j) (P x))
    (ph : ∀ x, P (z x) = b • P x) (inj : ∀ x, z x = b • x → P x = 0 → x = 0) :
    ThreePoints F Q s r P z b := by
  obtain ⟨E,hE⟩ := column_equiv pos pz nb rb P ph inj im
  let S := piece s r ⟨0,pos⟩
  obtain ⟨L,hL⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let back := (part z b).subtype.comp (E.symm.toLinearMap.comp L)
  have left (w) (hw : w ∈ part z b) : back (P w) = w := by
    let v : part z b := ⟨w,hw⟩
    change (E.symm (L (P v.val))).val = v.val
    rw [← hE v,show L (E v).val = E v from LinearMap.congr_fun hL (E v),E.symm_apply_apply]
  have fix (w) (_ : w ∈ part z b) : r (P w) = P w := by
    have t := End.mem_eigenspace_iff.mp (im.le (LinearMap.mem_range_self P w))
    simpa using t
  intro a na ra
  choose T ht using rotate_three inv rad Q back pos per na ra
  refine ⟨T,fun y hy x hx => ?_⟩
  have exists_w (u) (au : u ∈ part g a⁻¹) (k) :
      ∃ w ∈ part z b, P w = s.twist.YM u k x := by
    have m : s.twist.YM u k x ∈ S :=
      End.mem_eigenspace_iff.mpr (by simpa using into_column row na hx au k)
    let v : S := ⟨_,m⟩
    exact ⟨_,(E.symm v).property,(hE _).symm.trans (congrArg Subtype.val (E.apply_symm_apply v))⟩
  have rot (k d) : Rotates F Q s P z a b x y k d (T k d y x) := by
    obtain ⟨dt,at',t⟩ := ht k d y x
    refine ⟨dt,at',fun u du au w bw eq => ?_⟩
    rw [t u du au,← eq,left w bw]
  refine ⟨fun k d => three_ward inv rad pos per na ra (ht k d y x) (ht (k-n) (d-1) y x),?_,?_,?_⟩
  · intro k d v
    refine ⟨fun hv => sub_eq_zero.mp (detect_three inv rad pos per na ra
      ((V.grading d).sub_mem hv.1 (rot k d).1) ((part g a).sub_mem hv.2.1 (rot k d).2.1) ?_),
      fun eq => eq.symm ▸ rot k d⟩
    intro u du au
    obtain ⟨w,bw,eq⟩ := exists_w u au k
    rw [map_sub,LinearMap.sub_apply,hv.2.2 u du au w bw eq,(rot k d).2.2 u du au w bw eq,sub_self]
  · intro nx ny
    obtain ⟨k,d,u,du,au,ne⟩ := three_live iq rq pos per pz na ra nb rb row.lift.act P back fix left hx nx hy ny
    exact ⟨k,d,fun zero => ne (by rw [← (ht k d y x).2.2 u du au,zero,map_zero,LinearMap.zero_apply])⟩
  · intro h m wx my k d live
    by_contra ne
    apply live
    apply detect_three inv rad pos per na ra (rot k d).1 (rot k d).2.1
    intro u du au
    have wt := Fractional.shifts s.twist pos (by rw [pow_right_comm,per,one_pow]) du wx k
    by_cases zero : s.twist.YM u k x = 0
    · rw [(ht k d y x).2.2 u du au,zero,map_zero,map_zero]
    have m0 : s.twist.YM u k x ∈ S :=
      End.mem_eigenspace_iff.mpr (by simpa using into_column row na hx au k)
    obtain ⟨j,ej⟩ := row.weight ⟨0,pos⟩ _ _ wt m0 zero
    simp at ej
    rw [ej] at wt ne
    obtain ⟨w,jw,bw,eq⟩ := lift_weight pos pz nb rb e s.twist P act ph inj j (im.ge m0) wt
    rw [(rot k d).2.2 u du au w bw eq]
    exact Q.orthogonal_of_ne (fun t => ne (by rw [t])) my jw

/-- Apply to each actual nonidentity sector, including composite powers. -/
theorem sector_three_points (sv : StronglyRational V) (sw : StronglyRational W)
    (hn : 1 < n) (ord : orderOf g = n) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {e : ExtendsFixed g W} (edge : Sector n i e z b) :
    ∃ (F : InvariantForm V) (Q : InvariantForm W) (t : Sample (g^i) n)
      (R : End ℂ t.carrier) (P : B →ₗ[ℂ] t.carrier),
      F.IsFullyInvariant ∧ Q.IsFullyInvariant ∧ F.form V.vacuum V.vacuum = 1 ∧
      Q.form W.vacuum W.vacuum = 1 ∧ Row t R ∧
      LinearMap.range P = piece t R ⟨0,lt_trans zero_lt_one hn⟩ ∧
      (∀ u j x, P (W.smul (e.f u) j x) = t.twist.YM u.val ((n:ℤ)*j) (P x)) ∧
      (∀ x, P (z x) = b • P x) ∧ (∀ x, z x = b • x → P x = 0 → x = 0) ∧
      ThreePoints F Q t R P z b := by
  obtain ⟨F,inv,rad,vac⟩ := DoubleCover.normalized sv
  obtain ⟨Q,iq,rq,unit⟩ := DoubleCover.normalized sw
  obtain ⟨t,R,P,row,im,act,ph,inj⟩ := sector_row hn ord sv.simple edge
  exact ⟨F,Q,t,R,P,inv,iq,vac,unit,row,im,act,ph,inj,
    three_points (e := e) inv rad iq rq (by omega) (by rw [← ord,pow_orderOf_eq_one])
      pz nb rb row im act ph inj⟩

/-- For each nonzero pair at the specified weights the support in
ordinary degree is a nonempty final interval. -/
theorem fricke_series {F : InvariantForm V} {Q : InvariantForm W}
    {P : B →ₗ[ℂ] s.carrier} (data : ThreePoints F Q s r P z b) (hn : 1 < n)
    (na : a ≠ 0) (ra : a^n = 1) {x y m}
    (hx : r x = a • x) (wx : x ∈ s.twist.weight (1 - 1/(n:ℂ))) (nx : x ≠ 0)
    (hy : y ∈ part z b⁻¹) (my : y ∈ W.grading m) (ny : y ≠ 0) :
    ∃ f : ℤ → A, (∀ d v, Rotates F Q s P z a b x y ((d-m)*n-1) d v ↔ v = f d) ∧
      (∃ d, f d ≠ 0) ∧ (∀ d t, d ≤ t → f d ≠ 0 → f t ≠ 0) ∧
      (∀ d, d < 0 → f d = 0) := by
  obtain ⟨T,hT⟩ := data a na ra
  obtain ⟨ward,rot,live,rule⟩ := hT y hy x hx
  obtain ⟨k,d,nz⟩ := live nx ny
  have eq := rule _ _ wx my k d nz
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have index : (d-m)*(n:ℤ)-1 = k := by
    field_simp at eq
    have t : ((d:ℂ)-m)*n-1 = k := by linear_combination (norm := ring_nf) eq
    exact_mod_cast t
  refine ⟨fun j => T ((j-m)*n-1) j y x,fun j => rot _ j,⟨d,by simpa only [index] using nz⟩,
    fun j t ge h => fricke_tail (V := V) hn m (fun k l => T k l y x) ward h t ge,?_⟩
  intro j neg
  have h := ((rot ((j-m)*n-1) j _).mpr rfl).1
  rwa [V.positivity _ neg,Submodule.mem_bot] at h

#print axioms fricke_series
#print axioms detect_three
#print axioms three_points
#print axioms sector_three_points

#print axioms dual_phase
#print axioms rotate_three
#print axioms three_live
end MonsterRoute.PowerSectors
end
