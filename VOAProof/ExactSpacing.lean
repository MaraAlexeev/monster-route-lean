import LambertRotation
import ReverseIterate

/-! The grading of a positive lowest twist cannot live on a coarser
arithmetic progression when the symmetry has exact order N. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset

variable (s : Sample g N)

theorem visible_on_bottom (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V)
    (v : A) (h : ∀ k, s.twist.YM v k s.x = 0) : v = 0 := by
  let S : Submodule ℂ A :=
    { carrier := {u | ∀ k, s.twist.YM u k s.x = 0}
      zero_mem' := by intro k; simp
      add_mem' := by intro a b ha hb k; simp [ha k,hb k]
      smul_mem' := by intro c a ha k; simp [ha k] }
  have stable (u w : A) (l : ℤ) (hw : w ∈ S) : V.smul u l w ∈ S := by
    let D : Unit → Sample g N := fun _ => s
    have z (p q : ℤ) : op D u p (op D w q (fun _ => s.x)) ∈ (⊥ : Submodule ℂ (Tuple D)) := by
      rw [Submodule.mem_bot]
      funext i
      change s.twist.YM u p (s.twist.YM w q s.x) = 0
      rw [show s.twist.YM w q s.x = 0 from hw q,map_zero]
    intro n
    have t := Fractional.iterate D pos per u w _ _ z l n
    rw [Submodule.mem_bot] at t
    exact congrFun t ()
  rcases sr.simple.2 S stable with e|e
  · have t : v ∈ S := h
    rwa [e,Submodule.mem_bot] at t
  have a : V.vacuum ∈ S := by rw [e]; trivial
  have t : s.twist.YM V.vacuum (-(N:ℤ)) s.x = 0 := a _
  exact (s.ne (by simpa [s.twist.vacuum_YM] using t)).elim

theorem bottom_shift (pos : 0 < N) (per : g^N = 1) {u : A} {d : ℤ}
    (hu : u ∈ V.grading d) (k : ℤ) :
    s.twist.YM u k s.x ∈ piece s ((d-1)*N-k) := by
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  unfold piece level
  rw [show s.w + (((d-1)*(N:ℤ)-k:ℤ):ℂ)/N = s.w + d - (k:ℂ)/N - 1 by
    push_cast; field_simp; ring]
  exact shifts s.twist pos per hu s.mem k

theorem next_level (pos : 0 < N) (per : g^N = 1) (nz : s.w ≠ 0) :
    piece s N ≠ ⊥ := by
  intro no
  have lo := bottom_shift s pos per V.conformal_mem (2*N)
  have hi := bottom_shift s pos per V.conformal_mem 0
  rw [show ((2:ℤ)-1)*N-2*N = -(N:ℤ) by ring,negative s pos (by omega),Submodule.mem_bot] at lo
  rw [show ((2:ℤ)-1)*N-0 = N by ring,no,Submodule.mem_bot] at hi
  have e : V.conformalVector ∈ g.twistedEigenspace N 0 := by
    rw [← phase_eq,pow_zero]
    exact fixed.mpr g.map_omega
  have t := s.twist.jacobi 0 _ e V.conformalVector s.x 0 0 (2*N) (by simp)
  rw [finsum_eq_single _ 0,finsum_eq_single _ 0] at t
  · have z : V.smul V.conformalVector 0 V.conformalVector = V.T V.conformalVector := by
      rw [V.T_eq_Lneg1]; rfl
    simp only [Nat.cast_zero,zero_mul,zero_add,add_zero,sub_zero,hi,lo,map_zero,smul_zero,
      sub_self,cbinom_zero,one_smul,z] at t
    rw [translated s.twist pos e,show 2*(N:ℤ)-N=N by omega,s.twist.L0_weight _ _ s.mem] at t
    have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    push_cast at t
    rw [mul_div_cancel_right₀ _ p] at t
    exact (smul_ne_zero (by norm_num : -(2:ℂ) ≠ 0) (smul_ne_zero nz s.ne)) t.symm
  · intro i hi
    have z := binomial_int 0 i
    rw [cbz_zero_left,ite_eq_right (by omega),Int.cast_zero] at z
    rw [Int.cast_zero,zero_div,z,zero_smul]
  · intro i hi
    rw [cbz_zero_left,ite_eq_right hi,mul_zero,zero_smul]

#print axioms visible_on_bottom
#print axioms next_level
end MonsterRoute.Heat.Twining
end

/-! If all occupied levels are divisible by b, then the mode degrees
force every eigenphase to be a power of the b-th step. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset

variable (s : Sample g N)

theorem coarse_modes (pos : 0 < N) (per : g^N = 1) {b : ℕ} (bn : b ∣ N)
    (coarse : ∀ n : ℕ, piece s n ≠ ⊥ → b ∣ n) (k : ℤ) (bad : ¬ (b:ℤ) ∣ k) (u : A) :
    s.twist.YM u k s.x = 0 := by
  let f : A →ₗ[ℂ] s.carrier :=
    { toFun := fun v => s.twist.YM v k s.x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have all : ⊤ ≤ LinearMap.ker f := by
    rw [← V.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun d v hv => LinearMap.mem_ker.mpr ?_
    change s.twist.YM v k s.x = 0
    have t := bottom_shift s pos per hv k
    let m := (d-1)*(N:ℤ)-k
    have z : piece s m = ⊥ := by
      by_contra ne
      have nn : 0 ≤ m := le_of_not_gt (fun h => ne (negative s pos h))
      have bm : (b:ℤ) ∣ m := by
        rw [← Int.toNat_of_nonneg nn]
        exact_mod_cast coarse m.toNat (by rwa [Int.toNat_of_nonneg nn])
      have dn : (b:ℤ) ∣ (d-1)*(N:ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast bn) _
      exact bad (by simpa [m] using dvd_sub dn bm)
    change s.twist.YM v k s.x ∈ piece s m at t
    rwa [z,Submodule.mem_bot] at t
  exact all (show u ∈ ⊤ from trivial)

theorem spacing_period (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V)
    (nz : s.w ≠ 0) {b : ℕ} (coarse : ∀ n : ℕ, piece s n ≠ ⊥ → b ∣ n) :
    ∃ d, N = b*d ∧ g^d = 1 := by
  have bn := coarse N (next_level s pos per nz)
  obtain ⟨d,eq⟩ := bn
  have full : part (g^d) 1 = ⊤ := by
    apply Fractional.split pos per
    intro j u hu
    rw [fixed]
    by_cases bj : b ∣ j
    · rw [← phase_eq] at hu
      obtain ⟨t,rfl⟩ := bj
      rw [power hu,← pow_mul,show b*t*d=N*t by rw [eq]; ring,
        pow_mul,(Fractional.primitive pos).pow_eq_one,one_pow,one_smul]
    have z : u = 0 := by
      apply visible_on_bottom s pos per sr
      intro k
      by_cases a : (k+j)%(N:ℤ) = 0
      · apply coarse_modes s pos per (show b ∣ N from ⟨d,eq⟩) coarse k
        intro bk
        have t : (b:ℤ) ∣ k+j := dvd_trans (by exact_mod_cast (show b ∣ N from ⟨d,eq⟩))
          (Int.dvd_of_emod_eq_zero a)
        exact bj (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub t bk))
      rw [s.twist.support _ _ hu _ a]
      rfl
    rw [z,map_zero]
  have e : g^d = 1 := Aut.ext (LinearEquiv.ext fun u => fixed.mp (by rw [full]; trivial))
  exact ⟨d,eq,e⟩

theorem exact_spacing (pos : 0 < N) (ord : orderOf g = N) (sr : StronglyRational V)
    (nz : s.w ≠ 0) {b : ℕ} (coarse : ∀ n : ℕ, piece s n ≠ ⊥ → b ∣ n) : b = 1 := by
  have per : g^N = 1 := ord ▸ pow_orderOf_eq_one g
  obtain ⟨d,eq,e⟩ := spacing_period s pos per sr nz coarse
  have hd := orderOf_dvd_of_pow_eq_one e
  rw [ord] at hd
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  have le := Nat.le_of_dvd dp hd
  have t : b*d ≤ 1*d := by omega
  have := Nat.le_of_mul_le_mul_right t dp
  have bp : b ≠ 0 := by intro z; rw [z,zero_mul] at eq; omega
  omega

#print axioms spacing_period
#print axioms exact_spacing
end MonsterRoute.Heat.Twining
end
