import VOA.Moonshine.TwistedPlus

namespace MonsterRoute.Twist
open VOA VOA.Moonshine VOA.TwistedHeisenberg VOA.TwistedSector
open VOA.Moonshine.LatticeTwisted

theorem level (d : ℕ) : ((levelT 24 d : ℚ) : ℂ) = 3/2 + (d:ℂ)/2 := by
  unfold levelT
  push_cast
  ring

theorem piece (d : ℕ) : leechTwistedModule.weight (3/2 + (d:ℂ)/2) =
    twGrading 24 leechT d := by
  rw [← level,leechTwistedModule_weight,weightLT_ratCast,twWeight_levelT]

theorem spectrum (z : ℂ) (h : leechTwistedModule.weight z ≠ ⊥) :
    ∃ d : ℕ, z = 3/2 + (d:ℂ)/2 := by
  by_contra! n
  apply h
  rw [leechTwistedModule_weight]
  exact weightLT_eq_bot _ _ (fun d e => n d (e.symm.trans (level d)))

theorem ground_dim : Module.finrank ℂ (leechTwistedModule.weight (3/2)) = 4096 := by
  have h := piece 0
  simp only [Nat.cast_zero,zero_div,add_zero] at h
  rw [h,finrank_twGrading,twCount_zero,one_mul,finrank_leechT]

theorem integral_part : (⨆ n : ℤ, leechTwistedModule.weight (n : ℂ)) = TP := by
  rw [TP_eq_twFixed,twFixed_eq_iSup_odd]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    by_cases h : leechTwistedModule.weight (n:ℂ) = ⊥
    · rw [h]; exact bot_le
    obtain ⟨d,e⟩ := spectrum _ h
    have t : (2:ℤ) * n = 3 + (d:ℤ) := by
      exact_mod_cast (show (2:ℂ) * n = 3 + (d:ℂ) by linear_combination 2*e)
    have od : Odd d := by rw [Nat.odd_iff]; omega
    rw [e,piece]
    exact le_iSup₂_of_le d od le_rfl
  · refine iSup₂_le fun d od => ?_
    obtain ⟨m,hm⟩ := od
    refine le_iSup_of_le ((m:ℤ)+2) ?_
    have eq : (((m:ℤ)+2:ℤ):ℂ) = 3/2 + (d:ℂ)/2 := by rw [hm]; push_cast; ring
    rw [eq,piece]

#print axioms ground_dim
#print axioms spectrum
#print axioms integral_part
end MonsterRoute.Twist
