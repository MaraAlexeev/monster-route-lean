import TwistEnergy

/-! A fractional creation operator cannot kill a homogeneous state. Its conjugate lowers the energy and is locally nilpotent. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (F : Frame V) {w : ℂ} {x : M} {j : ℕ}

theorem oscillator (i : Axis) (ph : (F.b i).val ∈ g.twistedEigenspace N j) (y : M) :
    T.YM (F.b i) (-(j:ℤ)) (T.YM (F.d i) j y) -
      T.YM (F.d i) j (T.YM (F.b i) (-(j:ℤ)) y) = (-(j:ℂ)/N) • y := by
  have h := T.jacobi j _ ph (F.d i) y 0 (-(j:ℤ)) j (by simp)
  rw [finsum_eq_single _ 0,Twist.first_two] at h
  · have z : V.smul (F.b i) 0 (F.d i) = 0 := congrArg Subtype.val (F.comm _ _)
    norm_num [cbinom,negOnePow,z,F.pair,F.dual,T.vacuum_YM] at h
    exact h
  · intro k hk
    have m := V.smul_mem_grading (F.b i).property (F.d i).property (0+k)
    rw [V.positivity _ (by omega),Submodule.mem_bot] at m
    rw [m]; simp
  · intro k hk
    rw [cbz_zero_left,ite_eq_right hk,mul_zero,zero_smul]

private theorem inject (P Q : End ℂ M) (c : ℂ) (nz : c ≠ 0)
    (comm : ∀ y, P (Q y) - Q (P y) = c • y) (y : M) (k : ℕ)
    (nil : (Q^k) y = 0) (kill : P y = 0) : y = 0 := by
  have eq (m : ℕ) : P ((Q^(m+1)) y) = (((m:ℂ)+1)*c) • (Q^m) y := by
    induction m with
    | zero => simpa [kill] using comm y
    | succ m ih =>
      rw [pow_succ' Q (m+1),End.mul_apply,sub_eq_iff_eq_add.mp (comm _),ih,map_smul,
        ← End.mul_apply,← pow_succ',← add_smul]
      push_cast
      ring_nf
  induction k with
  | zero => simpa using nil
  | succ k ih =>
    apply ih
    have t := eq k
    rw [nil,map_zero] at t
    exact (smul_eq_zero.mp t.symm).resolve_left (mul_ne_zero (by
      exact_mod_cast (Nat.succ_ne_zero k)) nz)

theorem raise (pos : 0 < N) (per : g^N = 1) (i : Axis) (hj : 0 < j)
    (ph : (F.b i).val ∈ g.twistedEigenspace N j) {a d : ℕ}
    (low : Bottom T ((a:ℂ)/N)) (live : T.weight ((d:ℂ)/N) ≠ ⊥) :
    T.weight (((d+j:ℕ):ℂ)/N) ≠ ⊥ := by
  obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let Q : End ℂ M := T.YM (F.d i) j
  have grade (m : ℕ) : (Q^m) y ∈ T.weight (((d:ℂ)-m*j)/N) := by
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [pow_succ',End.mul_apply,show ((d:ℂ)-(m.succ:ℕ)*j)/N =
        ((d:ℂ)-m*j)/N+((1:ℤ):ℂ)-((j:ℤ):ℂ)/N-1 by push_cast; ring]
      exact shifts T pos per (F.d i).property ih _
  have nil : (Q^(d+1)) y = 0 := by
    have t := grade (d+1)
    by_contra nz
    have b := low _ (fun e => nz (by rwa [e,Submodule.mem_bot] at t))
    have p : (0:ℝ) < N := by exact_mod_cast pos
    have l : (1:ℝ) ≤ j := by exact_mod_cast hj
    have tr : (a:ℝ)/N ≤ ((d:ℝ)-(d+1)*j)/N := by
      simpa only [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
        ← Complex.ofReal_sub,Complex.ofReal_re,Nat.cast_add,Nat.cast_one,← Complex.ofReal_one,
        ← Complex.ofReal_add] using b
    have := (div_le_div_iff_of_pos_right p).mp tr
    nlinarith
  intro e
  apply ne
  apply inject _ Q _ (div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hj.ne')) (by exact_mod_cast pos.ne'))
    (oscillator T F i ph) y (d+1) nil
  have t := shifts T pos per (F.b i).property hy (-(j:ℤ))
  rw [Int.cast_neg,show (d:ℂ)/N+((1:ℤ):ℂ)-((-(j:ℤ)):ℂ)/N-1 = ((d+j:ℕ):ℂ)/N by push_cast; ring,
    e,Submodule.mem_bot] at t
  exact t

#print axioms raise
end MonsterRoute.Fractional
