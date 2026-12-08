import FixedPowerModule
import VOA.Modules.LogTensorIntertwining

/-! The actual horizontal action is an intertwining operator over the
common fixed algebra. Off the fractional grid the whole progression
vanishes. On it we use twisted Jacobi with the first insertion fixed. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor

open Classical in
def horizontal (s : Sample (g^i) n) (q : ℂ) : A →ₗ[ℂ] End ℂ s.carrier :=
  if e : ∃ k : ℤ, q = (k:ℂ)/n then
    { toFun := fun v => s.twist.YM v e.choose
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  else 0

theorem on_grid (pos : 0 < n) (k : ℤ) (v : A) :
    horizontal s ((k:ℂ)/n) v = s.twist.YM v k := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have e : ∃ l : ℤ, (k:ℂ)/n = (l:ℂ)/n := ⟨k,rfl⟩
  have eq : k = e.choose := by exact_mod_cast (div_left_inj' nn).mp e.choose_spec
  rw [horizontal,dite_eq_left e]
  change s.twist.YM v e.choose = _
  rw [← eq]

theorem on_step (pos : 0 < n) (k j : ℤ) (v : A) :
    horizontal s ((k:ℂ)/n+j) v = s.twist.YM v (k+j*n) := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [← on_grid pos,show (((k+j*n:ℤ):ℂ)/n) = k/n+(j:ℂ) by
    push_cast; rw [add_div,mul_div_cancel_right₀ _ nn]]

theorem off_step (pos : 0 < n) {q : ℂ} (miss : ¬ ∃ k : ℤ, q = (k:ℂ)/n) (j : ℤ) :
    horizontal s (q+j) = 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [horizontal,dite_eq_right]
  rintro ⟨k,e⟩
  apply miss
  refine ⟨k-j*n,?_⟩
  push_cast
  rw [sub_div,mul_div_cancel_right₀ _ nn,← e,add_sub_cancel_right]

theorem horizontal_cut (pos : 0 < n) (v : A) (x : s.carrier) (q : ℂ) :
    ∃ K : ℤ, ∀ j ≥ K, horizontal s (q+j) v x = 0 := by
  by_cases e : ∃ k : ℤ, q = (k:ℂ)/n
  · obtain ⟨k,rfl⟩ := e
    obtain ⟨K,hK⟩ := s.twist.truncation v x
    refine ⟨max 0 (K-k),fun j hj => ?_⟩
    have le : j ≤ j*(n:ℤ) := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) (show 0 ≤ j by omega)
    rw [on_step pos,hK _ (by omega)]
  exact ⟨0,fun j _ => by rw [off_step pos e]; rfl⟩

theorem horizontal_der (pos : 0 < n) (per : g^n = 1) (v : A) (q : ℂ) :
    horizontal s q (V.T v) = (-q) • horizontal s (q-1) v := by
  by_cases e : ∃ k : ℤ, q = (k:ℂ)/n
  · obtain ⟨k,rfl⟩ := e
    rw [on_grid pos,show (k:ℂ)/n-1 = (k:ℂ)/n+((-1:ℤ):ℂ) by push_cast; ring,
      on_step pos,neg_one_mul,← sub_eq_add_neg]
    exact LinearMap.ext (fun x => Fractional.translate_all s.twist pos
      (by rw [pow_right_comm,per,one_pow]) v k x)
  have a := off_step (s := s) pos e 0
  have b := off_step (s := s) pos e (-1)
  simp at a
  simp [← sub_eq_add_neg] at b
  rw [a,b,LinearMap.zero_apply,LinearMap.zero_apply,smul_zero]

theorem horizontal_jacobi (pos : 0 < n)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (v : A) (x : s.carrier) (l p : ℤ) (q : ℂ) :
    (∑ᶠ j : ℤ, (negOnePow j * cbz l j) •
      (s.twist.YM u.val ((l+p-j)*n) (horizontal s (q+j) v x) -
        negOnePow l • horizontal s (l+q-j) v (s.twist.YM u.val ((p+j)*n) x))) =
      ∑ᶠ j : ℤ, cbz p j • horizontal s (p+q-j) (V.smul u.val (l+j) v) x := by
  have shift (a j : ℤ) : (a:ℂ)+q-j = q+((a-j:ℤ):ℂ) := by push_cast; ring
  simp only [shift]
  by_cases e : ∃ k : ℤ, q = (k:ℂ)/n
  · obtain ⟨k,rfl⟩ := e
    simp only [on_step pos,show ∀ a j : ℤ, k+(a-j)*n = a*n+k-j*n by intros; ring]
    exact fixed_jacobi pos u v x l p k
  simp only [off_step pos e,LinearMap.zero_apply,map_zero,smul_zero,sub_self,finsum_zero]

def plain (s : Sample (g^i) n) (q : ℂ) : ℕ → A →ₗ[ℂ] End ℂ s.carrier
  | 0 => horizontal s q
  | _+1 => 0

def horizontalIO (s : Sample (g^i) n) (pos : 0 < n) (per : g^n = 1) :
    LogIntertwiningOperator (fixedSource g).toWeakModule (fixedRow s pos).toWeakModule
      (fixedRow s pos).toWeakModule :=
  ⟨plain s,{
    logFinite := by
      intro v x q
      exact ⟨1,fun j hj => by cases j with
        | zero => omega
        | succ j => rfl⟩
    truncation := by
      intro v x q
      obtain ⟨K,hK⟩ := horizontal_cut pos v x q
      refine ⟨K,fun j hj d => ?_⟩
      cases d with
      | zero => exact hK j hj
      | succ d => rfl
    L_neg_one := by
      intro v q d
      cases d with
      | zero =>
        simp only [plain,LinearMap.zero_apply,smul_zero,add_zero]
        have e := horizontal_der (s := s) pos per v q
        rw [V.T_eq_Lneg1] at e
        exact e
      | succ d => simp [plain]
    jacobi := by
      intro u v x l p q d
      cases d with
      | succ d => simp [plain]
      | zero =>
        change (∑ᶠ j : ℤ, (negOnePow j * cbz l j) •
          (mode (restrictedY s u) (l+p-j) (horizontal s (q+j) v x) -
            negOnePow l • horizontal s (l+q-j) v (mode (restrictedY s u) (p+j) x))) =
          ∑ᶠ j : ℤ, cbz p j • horizontal s (p+q-j) (V.smul u.val (l+j) v) x
        simp only [restricted_mode]
        exact horizontal_jacobi pos u v x l p q
  }⟩

#print axioms horizontalIO
#print axioms horizontal_jacobi
end MonsterRoute.PowerSectors.Desc
end
