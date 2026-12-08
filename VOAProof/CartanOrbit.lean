import LieFlow
import CartanRegular

/-! Near a point whose Engel algebra is Cartan, every regular
point has a conjugate Engel algebra. -/
noncomputable section
namespace MonsterRoute.Periodic
open Module LieAlgebra LieSubalgebra Filter Topology
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
set_option maxHeartbeats 1200000


private theorem sweep (x : L) [(engel ℂ x).IsCartanSubalgebra] (v : L) :
    ∃ z : L, ∃ u ∈ engel ℂ x, v = u + ⁅z,x⁆ := by
  let A := ad ℂ L x
  have ss : A.IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (self_mem_engel ℂ x)
  have mem : v ∈ ⨆ b, A.eigenspace b := by rw [ss.iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _
    (motive := fun y => ∃ z : L, ∃ u ∈ engel ℂ x, y = u + ⁅z,x⁆) mem ?_
    ⟨0,0,(engel ℂ x).zero_mem,by simp⟩ ?_
  · intro b y hy
    have e : ⁅x,y⁆ = b • y := Module.End.mem_eigenspace_iff.mp hy
    by_cases h : b = 0
    · refine ⟨0,y,(mem_engel_iff _ _ _).mpr ⟨1,?_⟩,by simp⟩
      rw [pow_one,ad_apply,e,h,zero_smul]
    exact ⟨-(b⁻¹ • y),0,(engel ℂ x).zero_mem,by
      rw [zero_add,neg_lie,lie_skew,lie_smul,e,inv_smul_smul₀ h]⟩
  rintro y z ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
  exact ⟨a+c,b+d,(engel ℂ x).add_mem hb hd,by rw [add_lie]; abel⟩

private theorem line_orbit (x v : L) (t : ℂ) [(engel ℂ (t • v + x)).IsCartanSubalgebra] :
    ∀ᶠ r in 𝓝 t, ∃ (e : L ≃ₗ⁅ℂ⁆ L) (u : L), u ∈ engel ℂ (t • v + x) ∧ e u = r • v + x := by
  let f := (Module.finBasis ℂ L).equivFun
  let := NormedAddCommGroup.induced L _ f f.injective
  let := NormedSpace.induced ℂ L _ f
  let : CompleteSpace L := FiniteDimensional.complete ℂ L
  let b : L →ₗ[ℂ] L →L[ℂ] L :=
    { toFun := fun a => LinearMap.toContinuousLinearMap (ad ℂ L a)
      map_add' := by intro a c; ext y; exact add_lie a c y
      map_smul' := by intro c a; ext y; exact smul_lie c a y }
  let B := b.toContinuousLinearMap
  let H := (engel ℂ (t • v + x)).toSubmodule
  let a : H := ⟨_,self_mem_engel ℂ (t • v + x)⟩
  have n := orbit_neighborhood B (fun z y w => leibniz_lie z y w) H a (by
    intro w
    obtain ⟨z,u,hu,h⟩ := sweep (t • v + x) w
    exact ⟨z,⟨u,hu⟩,h⟩)
  have lim : Tendsto (fun r : ℂ => r • v + x) (𝓝 t) (𝓝 a.val) :=
    (continuous_id.smul continuous_const |>.add continuous_const).continuousAt
  filter_upwards [lim.eventually n] with r hr
  obtain ⟨e,u,eq,lie⟩ := hr
  let k : L →ₗ⁅ℂ⁆ L := { e.toLinearMap with map_lie' := fun {a b} => lie a b }
  exact ⟨⟨k,e.symm,fun x => e.symm_apply_apply x,fun x => e.apply_symm_apply x⟩,u,u.property,eq⟩

def Conjugate (H K : LieSubalgebra ℂ L) : Prop :=
  ∃ e : L ≃ₗ⁅ℂ⁆ L, H.map e.toLieHom = K

theorem local_conjugate (x v : L) (t : ℂ) [(engel ℂ (t • v + x)).IsCartanSubalgebra] :
    ∀ᶠ r in 𝓝 t, LieAlgebra.IsRegular ℂ (r • v + x) →
      Conjugate (engel ℂ (t • v + x)) (engel ℂ (r • v + x)) := by
  filter_upwards [line_orbit x v t] with r hr reg
  obtain ⟨e,u,hu,eq⟩ := hr
  let H := engel ℂ (t • v + x)
  let K := engel ℂ (r • v + x)
  have sub : H.map e.toLieHom ≤ K := by
    rintro _ ⟨y,hy,rfl⟩
    have ab : ⁅u,y⁆ = 0 := congrArg Subtype.val
      (trivial_lie_zero H H ⟨u,hu⟩ ⟨y,hy⟩)
    refine (mem_engel_iff _ _ _).mpr ⟨1,?_⟩
    rw [pow_one,ad_apply,← eq]
    change ⁅e u,e y⁆ = 0
    rw [← e.map_lie,ab,map_zero]
  have dim : finrank ℂ K ≤ finrank ℂ (H.map e.toLieHom) := by
    rw [← (equivMapOfInjective e.toLieHom H e.injective).toLinearEquiv.finrank_eq]
    exact ((isRegular_iff_finrank_engel_eq_rank ℂ _).mp reg).le.trans
      (rank_le_finrank_engel ℂ _)
  exact ⟨e,LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (show (H.map e.toLieHom).toSubmodule ≤ K.toSubmodule from sub) dim)⟩

#print axioms local_conjugate
end MonsterRoute.Periodic
