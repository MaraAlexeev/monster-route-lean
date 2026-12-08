import ExactReturns
import ProbePhase

/-! The single readings of an original-row state are the padded
ordinary modes of the common algebra. -/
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


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
open Fractional.Recovery
namespace ReturnGrid
variable {T : ReturnGrid e n} {j : Fin n} (C : T.Column j)

include C in
theorem base_read (sv : V.IsSimple) (x : T.cell j T.baseIndex)
    (v : (orbifold (Subgroup.zpowers g)).carrier) (k : ℤ) :
    singles (T.rows T.baseIndex).Z T.z (T.a^T.baseIndex.val) k (e.f v) x.val =
      padded V n v.val k (T.output j x) := by
  by_cases d : (n:ℤ) ∣ k
  · obtain ⟨m,rfl⟩ := d
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast T.pos.ne'
    change (T.rows T.baseIndex).Z.val ((((n:ℤ)*m:ℤ):ℂ)/n)
      (avg T.z n (T.a^0)⁻¹ (e.f v)) x.val = _
    rw [pow_zero T.a,inv_one,avg_self T.pos one_ne_zero (fixed.mpr (T.fixed_image v)),
      mul_comm (n:ℤ),padded_at T.pos,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ nn,
      vacuum_fixed]
    rfl
  have ph : e.f v ∈ (T.z^C.c).twistedEigenspace n 0 := by
    rw [← phase_eq,pow_zero (Fractional.root n),mem,power (fixed.mpr (T.fixed_image v)),one_pow]
  rw [← C.arrow_return sv,C.arrow_support _ _ ph k (by rw [Nat.cast_zero,add_zero];exact fun h => d (Int.dvd_of_emod_eq_zero h)),LinearMap.zero_apply,map_zero,padded_off _ d,LinearMap.zero_apply]

theorem probe_alignment (i : Fin n) :
    ((Fractional.root n ^ j.val)⁻¹)^i.val =
      Fractional.root n ^ ((C.probe i).index*C.c) := by
  rw [pow_mul,(C.probe i).root,inv_pow,inv_pow,pow_right_comm T.a,C.align]

theorem bound_integer (n : ℕ) (c t : ℤ) :
    Recovery.bound n 0 (c:ℂ) t = (t+c)*(n:ℤ) := by
  unfold Recovery.bound
  rw [Complex.intCast_re,sub_zero,show (n:ℝ)*((c:ℝ)+t) = (((t+c)*(n:ℤ):ℤ):ℝ) by push_cast;ring,
    Int.ceil_intCast]

#print axioms base_read
#print axioms probe_alignment
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
