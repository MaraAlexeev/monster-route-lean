import ThreePoint

/-! The two other infinitesimal changes of coordinate. Move a Virasoro
mode across the projection between column zero and the actual destination,
then use the twisted commutator in the original row. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}
local notation "Y" => s.twist.YM
local notation "ω" => V.conformalVector

private theorem neutral : ω ∈ (g^i).twistedEigenspace n 0 := by
  rw [← phase_eq,pow_zero]
  exact fixed.mpr (g^i).map_omega

theorem minus_comm (pos : 0 < n) (per : g^n = 1) (u : A) (k : ℤ) (x : s.carrier) :
    Y ω 0 (Y u k x) - Y u k (Y ω 0 x) = -((k:ℂ)/n) • Y u (k-n) x := by
  have t := s.twist.jacobi 0 _ neutral u x 0 0 k (by simp)
  rw [finsum_eq_single _ (0:ℤ),finsum_eq_single _ (0:ℕ)] at t
  · rw [← translate_all s.twist pos (by rw [pow_right_comm,per,one_pow]),V.T_eq_Lneg1]
    change _ = Y (V.smul ω 0 u) k x
    simpa [cbinom,negOnePow] using t
  · intro j ne
    have h : cbinom 0 j = 0 := by
      rw [cbinom,Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero ne)) (by simp),zero_div]
    simp [h]
  · intro j ne
    rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]

theorem plus_comm (pos : 0 < n) (per : g^n = 1) {u d} (du : u ∈ V.grading d)
    (k : ℤ) (x : s.carrier) :
    Y ω (2*n) (Y u (k-n) x) - Y u (k-n) (Y ω (2*n) x) =
      Y (V.L 1 u) (k-n) x + (2*(d:ℂ)-(k:ℂ)/n-1) • Y u k x := by
  have t := s.twist.jacobi 0 _ neutral u x 0 (2*n) (k-n) (by simp)
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [show ((2*(n:ℤ):ℤ):ℂ)/n = 2 by push_cast; field_simp,
    finsum_eq_single _ (0:ℤ),finsum_eq_sum_of_support_subset _ (s := Finset.range 3)] at t
  · have der := translate_all s.twist pos (by rw [pow_right_comm,per,one_pow]) u (k+n) x
    rw [V.T_eq_Lneg1,add_sub_cancel_right] at der
    change Y (V.smul ω 0 u) (k+n) x = _ at der
    have en : V.smul ω 1 u = (d:ℂ) • u := V.L_zero_grading _ du
    change _ = Y (V.smul ω 2 u) (k-n) x + _
    norm_num [Finset.sum_range_succ,cbinom,Finset.prod_range_succ,Nat.factorial,negOnePow,
      show 2*(n:ℤ)+(k-n) = k+n by ring,show k+(n:ℤ)-2*n = k-n by ring] at t
    rw [der,en,map_smul,Pi.smul_apply,LinearMap.smul_apply] at t
    push_cast at t
    rw [add_div,div_self nn] at t
    linear_combination (norm := module) t
  · intro j hj
    by_contra no
    have ge : 3 ≤ j := by simpa using no
    have e : cbinom 2 j = 0 := by
      rw [cbinom,Finset.prod_eq_zero (Finset.mem_range.mpr (show 2 < j by omega)) (by norm_num),zero_div]
    exact hj (by simp [e])
  · intro j ne
    rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]

theorem Lphase (p : ℤ) {v} (hv : v ∈ part g a) : V.L p v ∈ part g a := by
  apply mem.mpr
  change g (V.smul ω (p+1) v) = a • V.smul ω (p+1) v
  rw [g.map_smul',g.map_omega,mem.mp hv,PreVertexAlgebra.smul_smul_right]

theorem Yphase (row : Row s r) (k : ℤ) {x} (hx : r x = a • x) :
    r (Y ω k x) = a • Y ω k x := by
  rw [row.lift.act,g.map_omega,hx,map_smul]

/-- The column relations needed in the calculation. -/
structure Passage (s : Sample (g^i) n) (r : End ℂ s.carrier) (P : B →ₗ[ℂ] s.carrier)
    (z : Aut W) (b : ℂ) : Prop where
  row : Row s r
  onto : ∀ t, r t = t → ∃ w ∈ part z b, P w = t
  stress : ∀ w l, P (W.L l w) = s.twist.YM V.conformalVector ((l+1)*n) (P w)

theorem passage {e : ExtendsFixed g W} (pos : 0 < n) (pz : z^n = 1)
    (nb : b ≠ 0) (rb : b^n = 1) (row : Row s r)
    (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (act : ∀ u j x, P (W.smul (e.f u) j x) = Y u.val ((n:ℤ)*j) (P x))
    (ph : ∀ x, P (z x) = b • P x)
    (inj : ∀ x, z x = b • x → P x = 0 → x = 0) : Passage s r P z b := by
  obtain ⟨E,hE⟩ := column_equiv pos pz nb rb P ph inj im
  constructor
  · exact row
  · intro t ht
    have m : t ∈ piece s r ⟨0,pos⟩ := End.mem_eigenspace_iff.mpr (by simpa using ht)
    let v : piece s r ⟨0,pos⟩ := ⟨t,m⟩
    exact ⟨_,(E.symm v).property,(hE _).symm.trans (congrArg Subtype.val (E.apply_symm_apply v))⟩
  · intro w l
    change P (W.smul W.conformalVector (l+1) w) = _
    rw [← e.conformal,act,mul_comm (l+1)]
    rfl


/-- The unique tensors before changing insertion positions. -/
def tensorAt (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1) :=
  Classical.choose (data a na ra)

variable (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
local notation "C" => tensorAt data na ra
local notation "R" => Passage s r P z b
local notation "D" => Y ω 0
local notation "H" => Y ω (2*n)

theorem tensor_spec {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k d) :
    Rotates F Q s P z a b x y k d (C k d y x) :=
  ((Classical.choose_spec (data a na ra) y hy x hx).2.1 k d _).mpr rfl

theorem raw_minus (pos : 0 < n) (per : g^n = 1)
    (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pass : R) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k d : ℤ) :
    C k d y (D x) = C k d (W.L 1 y) x + ((k:ℂ)/n) • C (k-n) d y x := by
  have t := tensor_spec data na ra hy (Yphase pass.row 0 hx) k d
  have u := tensor_spec data na ra (Lphase 1 hy) hx k d
  have v := tensor_spec data na ra hy hx (k-n) d
  apply sub_eq_zero.mp
  apply detect_three inv rad pos per na ra
    ((V.grading d).sub_mem t.1 ((V.grading d).add_mem u.1 ((V.grading d).smul_mem _ v.1)))
    ((part g a).sub_mem t.2.1 ((part g a).add_mem u.2.1 ((part g a).smul_mem _ v.2.1)))
  intro f df af
  obtain ⟨w,bw,pw⟩ := pass.onto _ (into_column pass.row na hx af k)
  obtain ⟨w',bw',pw'⟩ := pass.onto _ (into_column pass.row na hx af (k-n))
  have m : P (W.L (-1) w + ((k:ℂ)/n) • w') = Y f k (D x) := by
    rw [map_add,pass.stress,pw,map_smul,pw',neg_add_cancel,zero_mul]
    linear_combination (norm := module) minus_comm pos per f k x
  rw [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    t.2.2 f df af _ ((part z b).add_mem (Lphase (-1) bw) ((part z b).smul_mem _ bw')) m,
    u.2.2 f df af _ bw pw,v.2.2 f df af _ bw' pw',Q.virasoro_adj,map_add,map_smul,sub_self]

theorem raw_plus (pos : 0 < n) (per : g^n = 1)
    (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pass : R) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k d : ℤ) :
    C (k-n) d (W.L (-1) y) x = C (k-n) d y (H x) +
      V.L (-1) (C (k-n) (d-1) y x) + (2*(d:ℂ)-(k:ℂ)/n-1) • C k d y x := by
  have t := tensor_spec data na ra (Lphase (-1) hy) hx (k-n) d
  have u := tensor_spec data na ra hy (Yphase pass.row (2*n) hx) (k-n) d
  have v := tensor_spec data na ra hy hx (k-n) (d-1)
  have w := tensor_spec data na ra hy hx k d
  have wt : V.L (-1) (C (k-n) (d-1) y x) ∈ V.grading d := by
    have q := L_neg_one_raise V v.1
    rwa [sub_add_cancel] at q
  apply sub_eq_zero.mp
  let S := V.grading d
  let J := part g a
  apply detect_three inv rad pos per na ra
    (S.sub_mem t.1 (S.add_mem (S.add_mem u.1 wt) (S.smul_mem _ w.1)))
    (J.sub_mem t.2.1 (J.add_mem (J.add_mem u.2.1 (Lphase (-1) v.2.1)) (J.smul_mem _ w.2.1)))
  intro f df af
  obtain ⟨o,bo,po⟩ := pass.onto _ (into_column pass.row na hx af (k-n))
  obtain ⟨p,bp,pp⟩ := pass.onto _ (into_column pass.row na hx (Lphase 1 af) (k-n))
  obtain ⟨q,bq,pq⟩ := pass.onto _ (into_column pass.row na hx af k)
  let c := 2*(d:ℂ)-(k:ℂ)/n-1
  have m : P (W.L 1 o - (p+c • q)) = Y f (k-n) (H x) := by
    rw [map_sub,pass.stress,po,map_add,pp,map_smul,pq]
    change H (Y f (k-n) x) - (Y (V.L 1 f) (k-n) x + c • Y f k x) = _
    unfold c
    linear_combination (norm := module) plus_comm pos per df k x
  have bf := Lphase 1 af
  simp only [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
  rw [t.2.2 f df af _ bo po,
    u.2.2 f df af _ ((part z b).sub_mem (Lphase 1 bo) ((part z b).add_mem bp ((part z b).smul_mem c bq))) m,
    F.virasoro_adj,neg_neg,v.2.2 _ (V.L_one_lower df) bf _ bp pp,
    w.2.2 f df af _ bq pq,Q.virasoro_adj,neg_neg,map_sub,map_add,map_smul]
  unfold c
  abel

#print axioms raw_minus
#print axioms raw_plus

#print axioms minus_comm
#print axioms plus_comm
#print axioms passage
end MonsterRoute.PowerSectors.Desc
end
