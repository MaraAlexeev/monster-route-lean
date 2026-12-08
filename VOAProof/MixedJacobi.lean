import ThreePoint

/-! A Jacobi identity for the three-point coefficients. All the
operations in the identity come from the two endpoints and their
actual twist rows. One of the insertions may be any fixed state. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
  {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "Y" => s.twist.YM

/-- A common finite range for all three expansions. -/
def NumeratorCut (s : Sample (g^i) n) (u v : A) (x : s.carrier) (l p q : ℤ) (D : ℕ) : Prop :=
  ∀ j : ℕ, D ≤ j → s.twist.YM u (p+j*n) x = 0 ∧
    s.twist.YM v (q+j*n) x = 0 ∧ V.smul u (l+j) v = 0

theorem numerator_cut (pos : 0 < n) (u v : A) (x : s.carrier) (l p q : ℤ) :
    ∃ D, NumeratorCut s u v x l p q D := by
  obtain ⟨m,hm⟩ := s.twist.truncation u x
  obtain ⟨k,hk⟩ := s.twist.truncation v x
  obtain ⟨t,ht⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  refine ⟨(max (m-p) (max (k-q) (t-l+1))).toNat,fun j hj => ?_⟩
  have le : (j:ℤ) ≤ (j:ℤ)*n := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) (Int.natCast_nonneg j)
  exact ⟨hm _ (by omega),hk _ (by omega),ht _ (by omega)⟩

theorem finite_twisted {u : A} {j : ℕ} (phase : u ∈ (g^i).twistedEigenspace n j)
    {v : A} {x : s.carrier} {l p q : ℤ} {D : ℕ} (coset : (p+j) % (n:ℤ) = 0) (cut : NumeratorCut s u v x l p q D) :
    (∑ j ∈ Finset.range D, Fractional.coeff l j •
      (Y u (l*n+p-j*n) (Y v (q+j*n) x) -
       negOnePow l • Y v (l*n+q-j*n) (Y u (p+j*n) x))) =
    ∑ j ∈ Finset.range D, cbinom ((p:ℂ)/n) j • Y (V.smul u (l+j) v) (p+q-j*n) x := by
  classical
  have t := s.twist.jacobi j u phase v x l p q (by simpa using coset)
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range D).image (fun j : ℕ => (j:ℤ))),
    finsum_eq_sum_of_support_subset _ (s := Finset.range D)] at t
  · rw [Finset.sum_image (by exact Int.ofNat_injective.injOn)] at t
    exact t
  · intro j hj
    by_contra no
    obtain ⟨_,_,e⟩ := cut j (by simpa using no)
    exact hj (by simp [e])
  · intro j hj
    by_cases neg : j < 0
    · exact (hj (by dsimp only; rw [cbz_apply_neg _ neg,mul_zero,zero_smul])).elim
    refine Finset.mem_image.mpr ⟨j.toNat,?_,by omega⟩
    by_contra no
    obtain ⟨h,k,_⟩ := cut j.toNat (by simpa using no)
    rw [Int.toNat_of_nonneg (by omega)] at h k
    exact hj (by dsimp only; rw [h,k,map_zero,map_zero,smul_zero,sub_zero,smul_zero])

abbrev Cut (s : Sample (g^i) n) (u v : A) (x : s.carrier) (l p q : ℤ) (D : ℕ) :=
  NumeratorCut s u v x l (p*n) q D

theorem cut_exists (pos : 0 < n) (u v : A) (x : s.carrier) (l p q : ℤ) :
    ∃ D, Cut s u v x l p q D := numerator_cut pos u v x l (p*n) q

private theorem finite_identity (pos : 0 < n) {u : A} (fixedU : g u = u)
    {v : A} {x : s.carrier} {l p q : ℤ} {D : ℕ} (cut : Cut s u v x l p q D) :
    (∑ j ∈ Finset.range D, Fractional.coeff l j •
      (Y u (l*n+p*n-j*n) (Y v (q+j*n) x) -
       negOnePow l • Y v (l*n+q-j*n) (Y u (p*n+j*n) x))) =
    ∑ j ∈ Finset.range D, cbinom (p:ℂ) j • Y (V.smul u (l+j) v) (p*n+q-j*n) x := by
  have phase : u ∈ (g^i).twistedEigenspace n 0 := by
    rw [← phase_eq,pow_zero,fixed,power (fixed.mpr fixedU),one_pow,one_smul]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have h := finite_twisted phase (p := p*n) (by simp) cut
  rwa [show ((p*(n:ℤ):ℤ):ℂ)/(n:ℂ) = p by push_cast; field_simp] at h

variable {e : ExtendsFixed g W} {P : B →ₗ[ℂ] s.carrier}
  {F : InvariantForm V} {Q : InvariantForm W}
  {T : ℤ → ℤ → B →ₗ[ℂ] s.carrier →ₗ[ℂ] A}


/-- Extend the inverse of the actual projection on its selected phase.
Only the restriction to the range matters in the Jacobi identity. -/
theorem column_inverse (pos : 0 < n) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (ph : ∀ w, P (z w) = b • P w)
    (inj : ∀ w, z w = b • w → P w = 0 → w = 0) :
    ∃ back : s.carrier →ₗ[ℂ] B,
      (∀ t ∈ LinearMap.range P, back t ∈ part z b ∧ P (back t) = t) ∧
      ∀ w ∈ part z b, back (P w) = w := by
  obtain ⟨E,hE⟩ := column_equiv pos pz nb rb P ph inj rfl
  let S := LinearMap.range P
  obtain ⟨L,hL⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let back := (part z b).subtype.comp (E.symm.toLinearMap.comp L)
  have id (v : S) : L v.val = v := LinearMap.congr_fun hL v
  refine ⟨back,?_,?_⟩
  · intro t ht
    let v : S := ⟨t,ht⟩
    change (E.symm (L v.val)).val ∈ part z b ∧ P (E.symm (L v.val)).val = v.val
    rw [id v,← hE,E.apply_symm_apply]
    exact ⟨(E.symm v).property,rfl⟩
  · intro w hw
    let v : part z b := ⟨w,hw⟩
    change (E.symm (L (P v.val))).val = v.val
    rw [← hE v,id (E v),E.symm_apply_apply]

#print axioms column_inverse

/-- Evaluate a mixed three-point tensor with an additional fixed insertion.
Moving that insertion onto the other two legs gives the two ordered terms.
The insertion and all three mode indices are arbitrary. -/
theorem paired_jacobi (pos : 0 < n) (na : a ≠ 0) (row : Row s r)
    (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (act : ∀ u j x, P (W.smul (e.f u) j x) = Y u.val ((n:ℤ)*j) (P x))
    (back : s.carrier →ₗ[ℂ] B)
    (inverse : ∀ t ∈ LinearMap.range P, back t ∈ part z b ∧ P (back t) = t)
    (left : ∀ w ∈ part z b, back (P w) = w)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (fu : g u.val = u.val) (zu : z (e.f u) = e.f u)
    {c d : ℤ} (cu : u.val ∈ V.grading c) {v : A} (dv : v ∈ V.grading d) (av : v ∈ part g a⁻¹)
    {x : s.carrier} (hx : r x = a • x) (y : B)
    (read : ∀ k t x', r x' = a • x' → Rotates F Q s P z a b x' y k t (T k t y x'))
    {l p q : ℤ} {D : ℕ} (cut : Cut s u.val v x l p q D) :
    (∑ j ∈ Finset.range D, coeff l j •
      (Q.form y (W.smul (e.f u) (l+p-j) (back (Y v (q+j*n) x))) -
       negOnePow l • F.form (T (l*n+q-j*n) d y (Y u.val (p*n+j*n) x)) v)) =
    ∑ j ∈ Finset.range D, cbinom (p:ℂ) j •
      F.form (T (p*n+q-j*n) (c+d-(l+j)-1) y x) (V.smul u.val (l+j) v) := by
  have col {x' v'} (ax : r x' = a • x') (ph : v' ∈ part g a⁻¹) (j : ℤ) :
      Y v' j x' ∈ LinearMap.range P := by
    rw [im,piece,End.mem_eigenspace_iff]
    simpa using into_column row na ax ph j
  have eval {x' v' d'} (ax : r x' = a • x') (wt : v' ∈ V.grading d') (ph : v' ∈ part g a⁻¹) (j) :
      F.form (T j d' y x') v' = Q.form y (back (Y v' j x')) := by
    obtain ⟨bw,pw⟩ := inverse _ (col ax ph j)
    exact (read j d' x' ax).2.2 _ wt ph _ bw pw
  have shift (j) : r (Y u.val j x) = a • Y u.val j x := by
    rw [row.lift.act,fu,hx,map_smul]
  have prod (j) : V.smul u.val j v ∈ part g a⁻¹ := by
    simpa using multiply (fixed.mpr fu) av j
  have transport (p' j : ℤ) :
      W.smul (e.f u) p' (back (Y v j x)) = back (Y u.val (n*p') (Y v j x)) := by
    obtain ⟨bw,pw⟩ := inverse _ (col hx av j)
    have b' : W.smul (e.f u) p' (back (Y v j x)) ∈ part z b := by
      simpa using multiply (fixed.mpr zu) bw p'
    have t := left _ b'
    rw [act,pw] at t
    exact t.symm
  have h := congrArg ((Q.form y).comp back) (finite_identity pos fu cut)
  simp only [map_sum,map_smul,map_sub,LinearMap.comp_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro j _
    rw [transport,show (n:ℤ)*(l+p-j) = l*n+p*n-j*n by ring,
      eval (shift _) dv av]
  · intro j _
    rw [eval hx (V.smul_mem_grading cu dv _) (prod _)]


/-- Evaluate the uniquely determined tensor in the opposite ordinary phase. -/
def value (data : ThreePoints F Q s r P z b) {a : ℂ} (na : a ≠ 0) (ra : a^n = 1)
    (y : B) (x : s.carrier) (k d : ℤ) (u : A) : ℂ :=
  F.form ((Classical.choose (data a na ra)) k d y x) u

private theorem value_eq (data : ThreePoints F Q s r P z b) (pos : 0 < n)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    {back : s.carrier →ₗ[ℂ] B}
    (inv : ∀ t ∈ LinearMap.range P, back t ∈ part z b ∧ P (back t) = t)
    (na : a ≠ 0) (ra : a^n = 1) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    {u d} (du : u ∈ V.grading d) (au : u ∈ part g a⁻¹) (k : ℤ) :
    value data na ra y x k d u = Q.form y (back (Y u k x)) := by
  have col : Y u k x ∈ LinearMap.range P := by
    rw [im,piece,End.mem_eigenspace_iff]
    simpa using into_column row na hx au k
  obtain ⟨bw,pw⟩ := inv _ col
  have rot := (Classical.choose_spec (data a na ra) y hy x hx).2.1 k d
  exact ((rot _).mpr rfl).2.2 u du au _ bw pw

private theorem shift_phase {c : ℂ} (row : Row s r) {u x}
    (hu : u ∈ part g c) (hx : r x = a • x) (j : ℤ) :
    r (Y u j x) = (c*a) • Y u j x := by
  rw [row.lift.act,mem.mp hu,hx]
  simp [smul_smul,mul_comm]

/-- Both ordinary insertions may move. The two orders now read
different columns of the same row. Their weighted difference reads
the original column on the ordinary product. The only phase
restriction is conservation, and p lies in the actual support coset. -/
theorem moving_jacobi (data : ThreePoints F Q s r P z b) (pos : 0 < n)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (ph : ∀ w, P (z w) = b • P w)
    (inj : ∀ w, z w = b • w → P w = 0 → w = 0)
    {c f : ℂ} (na : a ≠ 0) (ra : a^n = 1)
    (nc : c ≠ 0) (rc : c^n = 1) (nf : f ≠ 0) (rf : f^n = 1) (balance : c*f = a⁻¹)
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    {u v : A} {d t : ℤ} (du : u ∈ V.grading d) (cu : u ∈ part g c)
    (tv : v ∈ V.grading t) (fv : v ∈ part g f)
    {j : ℕ} (phase : u ∈ (g^i).twistedEigenspace n j)
    {l p q : ℤ} {D : ℕ} (coset : (p+j) % (n:ℤ) = 0)
    (cut : NumeratorCut s u v x l p q D) :
    (∑ h ∈ Finset.range D, Fractional.coeff l h •
      (value data (mul_ne_zero nf na) (by rw [mul_pow,rf,ra,one_mul])
          y (Y v (q+h*n) x) (l*n+p-h*n) d u -
       negOnePow l • value data (mul_ne_zero nc na) (by rw [mul_pow,rc,ra,one_mul])
          y (Y u (p+h*n) x) (l*n+q-h*n) t v)) =
    ∑ h ∈ Finset.range D, cbinom ((p:ℂ)/n) h •
      value data na ra y x (p+q-h*n) (d+t-(l+h)-1) (V.smul u (l+h) v) := by
  obtain ⟨back,inv,_⟩ := column_inverse pos pz nb rb ph inj
  have ac : c = (f*a)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← mul_assoc,balance,inv_mul_cancel₀ na])
  have af : f = (c*a)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← mul_assoc,mul_comm f c,balance,inv_mul_cancel₀ na])
  have cu' : u ∈ part g (f*a)⁻¹ := ac ▸ cu
  have fv' : v ∈ part g (c*a)⁻¹ := af ▸ fv
  have prod (h) : V.smul u h v ∈ part g a⁻¹ := balance ▸ multiply cu fv h
  have h := congrArg ((Q.form y).comp back) (finite_twisted phase coset cut)
  simp only [map_sum,map_smul,map_sub,LinearMap.comp_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro m _
    rw [value_eq data pos row im inv _ _ hy (shift_phase row fv hx _) du cu',
      value_eq data pos row im inv _ _ hy (shift_phase row cu hx _) tv fv']
  · intro m _
    rw [value_eq data pos row im inv _ _ hy hx (V.smul_mem_grading du tv _) (prod _)]

#print axioms numerator_cut
#print axioms moving_jacobi

#print axioms cut_exists
#print axioms paired_jacobi
end MonsterRoute.PowerSectors
end
