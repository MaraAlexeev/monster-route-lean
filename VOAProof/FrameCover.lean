import ZhuFrames
import VOA.Moonshine.Generation
import VOA.Moonshine.MoonshineLRLiftXi

/-! Three frames cover the lattice part. In the first MOG column
the top coordinates of x, ξx and ξ²x sum to zero. At least one of
the three is even. The corresponding charge therefore belongs to
the even frame sublattice. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

open VOA.LatGen VOA.IntegralLattice ConwayNorton.M8 MonsterGriess.LeechMatch
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16

private theorem column (x : leech.carrier) :
    frameChar x = 0 ∨ frameChar (liftXi x) = 0 ∨ frameChar (liftXi (liftXi x)) = 0 := by
  let i := MonsterGriess.Code.coord 0 0
  let u := (leechEquiv x : Fin 24 → ℤ)
  have m : u ∈ MonsterGriess.codeLattice MonsterGriess.Code.C := (leechEquiv x).property
  obtain ⟨_,_,_,hd,hud,_⟩ := m
  have sum := liftXiInt_colSum u 0 (liftXiCol_parity hd hud 0).1
  have e : u i + liftXiInt u i + liftXiInt (liftXiInt u) i = 0 := by
    unfold i
    rw [liftXiInt_coord (liftXiInt u),sum]
    simp only [ite_true]
    omega
  have read (a : leech.carrier) : frameChar a = (((leechEquiv a : Fin 24 → ℤ) i : ℤ) : ZMod 2) := rfl
  rw [read,read,read,liftXi_coordinates (liftXi x),liftXi_coordinates x]
  change (u i : ZMod 2) = 0 ∨ (liftXiInt u i : ZMod 2) = 0 ∨ (liftXiInt (liftXiInt u) i : ZMod 2) = 0
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

private def xi : Aut leechVOAPlus :=
  leechPlusLatMorphAut liftXi liftXi_isometry liftXi_surjective

private theorem move_charge (p x) :
    xi (plusProj (latStateGen leech p x)) =
      latCob leech leech liftXi x • plusProj
        (latStateGen leech (fockMap (oscMatrix leech leech liftXi) p) (liftXi x)) := by
  apply Subtype.ext
  change latMorph leech leech liftXi (plusProj (latStateGen leech p x)).val = _
  rw [plusProj_coe,map_smul,map_add,latMorph_thetaLat,latMorph_latStateGen,
    Submodule.coe_smul_of_tower,plusProj_coe,map_smul,← smul_add,smul_comm]

private theorem in_frame (p x) (hx : frameChar x = 0) :
    plusProj (latStateGen leech p x) ∈ V0Sub.carrier := by
  rw [V0Sub_carrier,mem_frameSector',Extraspecial.sgn_zero,one_smul]
  apply Subtype.ext
  rw [plusFrameAut_coe,plusProj_coe,map_smul,map_add,chiLat_thetaLat,chiLat_latStateGen]
  simp [chiSign,hx,Extraspecial.sgn_zero]

theorem lattice_cover (S : Submodule ℂ VPlus)
    (h : ∀ j : Inclusion V0P leechVOAPlus, ∀ x, j.f x ∈ S) : S = ⊤ := by
  have base (g : Aut leechVOAPlus) (p x) (hx : frameChar x = 0) :
      g (plusProj (latStateGen leech p x)) ∈ S :=
    h ((asInclusion g).comp frameIn) ⟨_,in_frame p x hx⟩
  have all (p x) : plusProj (latStateGen leech p x) ∈ S := by
    rcases column x with a|a|a
    · exact base 1 p x a
    · rw [← xi.toLinearEquiv.symm_apply_apply (plusProj _),move_charge,map_smul]
      exact S.smul_mem _ (base xi⁻¹ _ _ a)
    · rw [← xi.toLinearEquiv.symm_apply_apply (plusProj _),move_charge,map_smul]
      rw [← xi.toLinearEquiv.symm_apply_apply (plusProj _),move_charge,map_smul,map_smul]
      exact S.smul_mem _ (S.smul_mem _ (base (xi⁻¹ * xi⁻¹) _ _ a))
  have cov : (⊤ : Submodule ℂ (LatModuleGen leech)) ≤ S.comap plusProj := by
    rw [← latStateGen_span leech,Submodule.span_le]
    rintro _ ⟨⟨p,x⟩,rfl⟩
    exact all p x
  apply eq_top_iff.mpr
  intro x _
  rw [← plusProj_of_mem x]
  exact cov (Submodule.mem_top (x := x.val))

#print axioms lattice_cover
end MonsterRoute.Canonical.ZhuTest
