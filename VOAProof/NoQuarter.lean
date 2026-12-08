import SignedLines

/-! Without a block of order four, the square cannot negate a
nonzero vector. The two signed shell sums then cancel line by line. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest
open VOA.AffineGeneral.LatticeLie Module Fractional Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "Λ" => leech.carrier
variable {N : ℕ} {g : Aut leechVOA}

theorem order_four {a : ℂ} (e : a^2 = -1) : orderOf a = 4 := by
  have h : a^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,e]; norm_num
  have d := orderOf_dvd_iff_pow_eq_one.mpr h
  have t : orderOf a ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨d,by decide⟩
  rw [show Nat.divisors 4 = {1,2,4} by decide] at t
  simp only [Finset.mem_insert,Finset.mem_singleton] at t
  by_contra ne
  have b : orderOf a ∣ 2 := by
    rcases t with t|t|t
    · rw [t]; decide
    · rw [t]
    exact (ne t).elim
  rw [orderOf_dvd_iff_pow_eq_one.mp b] at e
  norm_num at e

theorem no_negative_square (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, (F.b i).val ∈ g.twistedEigenspace N (r i))
    (no4 : ∀ i, periodAt N (r i) ≠ 4) (x : Λ) (nx : x ≠ 0) :
    Lifts.image (g^2) x ≠ -x := by
  let a (i) := (Fractional.root N ^ r i)^2 + 1
  have nz (i) : a i ≠ 0 := fun h => no4 i (order_four (eq_neg_of_add_eq_zero_left h))
  let L := currentMap (g^2) + 1
  let B := F.b.constr ℂ (fun i => (a i)⁻¹ • F.b i)
  have left : B.comp L = LinearMap.id := by
    apply F.b.ext
    intro i
    have t := ph i
    rw [← phase_eq,mem] at t
    have v := pow_eigen (g := g) (x := F.b i) (a := Fractional.root N ^ r i) (Subtype.ext t) 2
    have e : L (F.b i) = a i • F.b i := by
      unfold L
      rw [LinearMap.add_apply,v]
      simp [a,add_smul]
    rw [LinearMap.comp_apply,e,map_smul]
    simp [B,smul_smul,nz]
  intro h
  have e : currentMap (g^2) (integralCurrent x) = integralCurrent (Lifts.image (g^2) x) :=
    Subtype.ext (Lifts.on_current (g^2) x)
  have z : L (integralCurrent x) = 0 := by simp [L,e,h]
  have v := LinearMap.congr_fun left (integralCurrent x)
  rw [LinearMap.comp_apply,z,map_zero,LinearMap.id_apply] at v
  exact nx (integral_injective (v.symm.trans (map_zero integralCurrent).symm))

theorem signed_cancel_square (pn : 0 < N) (free : Lifts.Free g) (F : Frame leechVOA)
    (r : Axis → ℕ) (ph : ∀ i, (F.b i).val ∈ g.twistedEigenspace N (r i))
    (no4 : ∀ i, periodAt N (r i) ≠ 4) :
    signedMoment (angleTrace N r 1 1) + signedMoment (angleTrace N r 2 1) = 0 := by
  obtain ⟨S⟩ := leech_lines_exist
  rw [← transport_traces pn F r ph 1 (one_mul (1:ℤ)),← transport_traces pn F r ph 2 (one_mul (1:ℤ)),
    signed_sum S,signed_sum S,← Finset.sum_add_distrib,pow_one]
  apply Finset.sum_eq_zero
  intro i _
  have eq (x) : Lifts.image (g^2) x = Lifts.image g (Lifts.image g x) := by
    rw [sq,Lifts.image_mul]
  have n := no_negative_square F r ph no4 (S.v i) (line_ne S i)
  rw [eq] at n
  simp only [signed,one_smul]
  change oddPoly (leech.form _ (Lifts.image g (S.v i)) : ℂ) +
    oddPoly (leech.form _ (Lifts.image (g^2) (S.v i)) : ℂ) = 0
  rw [eq]
  exact line_cancel S i (Lifts.action g).toLinearMap (fun x => Lifts.pairing g x x) free n

#print axioms signed_cancel_square
end MonsterRoute.Canonical.Quartic
