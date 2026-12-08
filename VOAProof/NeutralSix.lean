import OrbitSix
import VOA.Moonshine.ZhuGenLattice

/-! Up to weight seven, every automorphism invariant is a pure
oscillator. The central sign removes the twisted part. The remaining
signs detect the charge modulo twice the Leech lattice. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine AutMonster ConwayNorton.M8 Neighbour Alcove
open HeisenbergN
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem doubled (a : leech.carrier) (ev : ∀ x, (2 : ℤ) ∣ leech.form x a) :
    ∃ b : leech.carrier, a = b+b := by
  have half (x) : 2 * (leech.form x a / 2) = leech.form x a := by
    have := ev x
    omega
  let f : leech.carrier →ₗ[ℤ] ℤ :=
    { toFun := fun x => leech.form x a / 2
      map_add' := by
        intro x y
        have t := half (x+y)
        rw [map_add,LinearMap.add_apply] at t ⊢
        have := half x
        have := half y
        omega
      map_smul' := by
        intro r x
        have t := half (r • x)
        rw [map_smul,LinearMap.smul_apply,smul_eq_mul] at t
        rw [RingHom.id_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
        apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        linear_combination t - r * half x }
  obtain ⟨w,h⟩ := Neighbour.perfect (f.comp leechIsometry.toLinearMap)
  let b := leechIsometry w
  have pair (x) : leech.form x b = leech.form x a / 2 := by
    obtain ⟨y,rfl⟩ := leechIsometry.surjective x
    exact (leech.isSymm.eq _ _).trans ((isometry_form w y).trans (h y))
  refine ⟨b,sub_eq_zero.mp ?_⟩
  by_contra ne
  -- Use the first slot as a single test vector.
  have z (y) : leech.form y (a-(b+b)) = 0 := by
    rw [map_sub,map_add,pair]
    have := half y
    omega
  exact (leech_posDef _ ne).ne' (z _)

private theorem even_charge {u : VPlus} (fix : ∀ g : Aut VnatVOA,
    g (inversionEmbedding.f u) = inversionEmbedding.f u) (a : leech.carrier)
    (nz : coordEα leech a u.val ≠ 0) : ∃ b : leech.carrier, a = b+b := by
  apply doubled
  intro x
  have e := congrArg Prod.fst (fix (extraVnatAut x))
  have h : chiLat leech (extraPairChar leech x) u.val = u.val :=
    congrArg Subtype.val (show extraLeechPlusAut x u = u from e)
  have t := congrArg (coordEα leech a) h
  rw [coordEα_chiLat,extraPairChar_sign] at t
  apply two_dvd_of_neg_one_zpow_eq_one
  exact (smul_left_injective ℂ nz) (t.trans (one_smul ℂ _).symm)

theorem neutral_seven {n : ℤ} (le : n ≤ 7) {x} (hx : x ∈ invariants VnatVOA n) :
    ∃ u : VPlus, x = inversionEmbedding.f u ∧
      ∃ p ∈ gradingZN (VOA.IntegralLattice.rank leech) n, u.val = latStateGen leech p 0 := by
  classical
  obtain ⟨u,rfl⟩ := (sign_fixed x).mp (hx.2 moonSign)
  let j : Inclusion leechVOAPlus VnatVOA := inversionEmbedding
  have m : u ∈ leechVOAPlus.grading n := by
    rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
    apply j.inj
    rw [j.hom.map_L j.conformal,map_smul]
    exact VnatVOA.L_zero_grading _ hx.1
  have grade (a) : coordEα leech a u.val ∈ gradingZN _ (n-halfNorm leech a) :=
    Triplet.coordEα_gradingLatGen leech n a m
  refine ⟨u,rfl,coordEα leech 0 u.val,by simpa [halfNorm] using grade 0,?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_coordEα
  intro a
  rw [map_sub,latStateGen,coordEα_apply]
  by_cases h : a = 0
  · simp [h]
  rw [ite_eq_right h,sub_zero]
  by_contra nz
  obtain ⟨b,rfl⟩ := even_charge hx.2 a nz
  have low := SigmaExist.form_ge_four (v := b) (by intro z; simp [z] at h)
  have t := grade (b+b)
  rw [gradingZN_of_neg,Submodule.mem_bot] at t
  · exact nz t
  · simp only [halfNorm,map_add,LinearMap.add_apply]
    omega

#print axioms neutral_seven
end MonsterRoute.Canonical.ZhuTest
