import PhaseJacobi

/-! No singular self-product survives when the positive modes
vanish. In particular the two adjacent operators commute. -/
noncomputable section
namespace MonsterRoute.Channels.Arrow
open VOA Module
set_option maxHeartbeats 1500000
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A X P M Z : LWModule W} {I : Arrow A A P} {J : Arrow P X Z}
    {K : Arrow A X M} {L : Arrow A M Z} {u : A.carrier}

theorem constant_zero (s : Skew (A:=A) (B:=A) (P:=P) I.val I.val)
    (high : ∀ n : ℕ, 0 < n → I.val n u u = 0) : I.val 0 u u = 0 := by
  have t := s u u (-1)
  rw [finsum_eq_single _ (0:ℕ) (fun j ne => by
    rw [show ((-1-(-1-(j:ℤ)):ℤ):ℂ) = (j:ℂ) by push_cast;ring,
      high j (Nat.pos_of_ne_zero ne),map_zero,smul_zero]),
    show negOnePow (-1) = -1 by rw [negOnePow,ite_eq_right (by rintro ⟨k,hk⟩;omega)]] at t
  simp at t
  have e : (2:ℂ) • I.val 0 u u = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero];exact t
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

private theorem front_zero (x : X.carrier) (p q : ℂ) :
    (∑ᶠ i, front K L u u x p q 0 i) = L.val p u (K.val q u x) := by
  unfold front
  rw [finsum_eq_single _ (0:ℤ) (fun i ne => by
    rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul])]
  simp [cbz_zero,negOnePow]

theorem commute (s : Skew (A:=A) (B:=A) (P:=P) I.val I.val)
    (high : ∀ n : ℕ, 0 < n → I.val n u u = 0)
    {x : X.carrier} {p q : ℂ} (h : Jacobi I J K L K L u u x p q 0) :
    L.val p u (K.val q u x) = L.val q u (K.val p u x) := by
  have all (n : ℕ) : I.val n u u = 0 := by
    rcases eq_or_ne n 0 with e|e
    · simpa only [e,Nat.cast_zero] using constant_zero s high
    exact high n (Nat.pos_of_ne_zero e)
  unfold Jacobi at h
  rw [front_zero,front_zero,show negOnePow 0 = 1 by simp [negOnePow],one_smul,
    finsum_eq_zero_of_forall_eq_zero (fun i => by
      rw [rear,Int.cast_zero,zero_add,all,map_zero,LinearMap.zero_apply,smul_zero])] at h
  exact sub_eq_zero.mp h

#print axioms commute
end MonsterRoute.Channels.Arrow
