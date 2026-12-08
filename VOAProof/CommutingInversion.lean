import LeechLifts

/-! An arbitrary fixed-point-free Leech lift commutes with a suitable
lift of inversion, even when the standard inversion does not commute. -/
noncomputable section
namespace MonsterRoute.Canonical.Lifts
open VOA VOA.LatGen VOA.Moonshine VOA.IntegralLattice
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "G" => Aut leechVOA

theorem inversion_image (a) : image leechTheta a = -a := by
  apply image_spec
  change thetaLat leech _ ∈ _
  rw [thetaLat_latChargeGen]
  exact mem_chargeSec leech _ _

theorem commuting_inversion {g : G} (free : Free g) :
    ∃ h : G, Commute g h ∧ orderOf h = 2 ∧ ∀ a, image h a = -a := by
  have sq := leechTheta_sq
  have same : action g = action (leechTheta * g * leechTheta) := by
    apply LinearEquiv.ext
    intro a
    change image g a = image _ a
    rw [image_mul,image_mul,inversion_image,inversion_image,image_neg,neg_neg]
  obtain ⟨u,diag,inter⟩ := same_lift_diagonal free same
  let h := leechTheta * u
  have comm : Commute g h := by
    have eq : u * g = leechTheta * g * leechTheta * u := Aut.ext (LinearEquiv.ext inter)
    change g * (leechTheta * u) = leechTheta * u * g
    rw [mul_assoc leechTheta u,eq]
    simp only [← mul_assoc,sq,one_mul]
  have inv (a) : image h a = -a := by unfold h; rw [image_mul,diag,inversion_image]
  have fr : Free h := by
    intro a ha
    rw [inv] at ha
    by_contra ne
    have t := congrArg (fun b => leech.form a b) ha
    rw [map_neg] at t
    have := leech_posDef a ne
    omega
  have p : h^2 = 1 := by
    apply (period fr _).mpr
    rw [← map_pow,pow_two]
    apply LinearEquiv.ext
    intro a
    change image (h*h) a = a
    rw [image_mul,inv,inv,neg_neg]
  have ne : h ≠ 1 := by
    intro e
    apply leechTheta_ne_one
    apply determines
    intro a
    have t := inv a
    rw [e,image_one] at t
    exact (thetaLat_latChargeGen leech a).trans (congrArg (latChargeGen leech) t.symm)
  exact ⟨h,comm,orderOf_eq_prime_iff.mpr ⟨p,ne⟩,inv⟩

#print axioms commuting_inversion
end MonsterRoute.Canonical.Lifts
