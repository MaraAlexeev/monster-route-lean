import ZhuFrames
import ExponentialGeneration
import VOA.Moonshine.LatticeMorph

/-! A lattice inclusion need not carry the smaller conformal vector to
the larger one. Preservation of the grading suffices for Zhu descent. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra VOA.LatGen
variable {B C : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  {V : VertexOperatorAlgebra B} {W : VertexOperatorAlgebra C}

structure GradedMap (V : VertexOperatorAlgebra B) (W : VertexOperatorAlgebra C) where
  f : B →ₗ[ℂ] C
  hom : IsVOAHom V W f
  energy : ∀ x, f (V.L 0 x) = W.L 0 (f x)

theorem translation {f : B →ₗ[ℂ] C} (h : IsVOAHom V W f) (x) :
    f (V.L (-1) x) = W.L (-1) (f x) := by
  rw [← T_eq_Lneg1,← T_eq_Lneg1]
  change f (V.smul x (-2) V.vacuum) = W.smul (f x) (-2) W.vacuum
  rw [h.map_smul,h.map_vacuum]

namespace GradedMap
variable (j : GradedMap V W)

theorem grade (n) {x} (hx : x ∈ V.grading n) : j.f x ∈ W.grading n := by
  rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff,← j.energy,
    V.L_zero_grading _ hx,map_smul]

theorem product (u v : B) : j.f (zhuMul V u v) = zhuMul W (j.f u) (j.f v) := by
  refine Parity.by_grade V (fun a => j.f (zhuMul V a v) = zhuMul W (j.f a) (j.f v))
    ?_ (by simp) ?_ u
  · intro n a ha
    rw [zhuMul_homogeneous V ha,zhuMul_homogeneous W (j.grade n ha),map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,j.hom.map_smul]
  · intro a b ha hb
    rw [zhuMul_add_left,map_add,ha,hb,map_add,zhuMul_add_left]

theorem descends : O V ≤ (O W).comap j.f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,b,rfl⟩
  change j.f _ ∈ O W
  rw [j.product,map_add,translation j.hom,j.energy]
  exact gen_mem_O W _ _

def algebraMap :
    letI := instRingA V
    letI := instAlgebraA V
    letI := instRingA W
    letI := instAlgebraA W
    VOA.A V →ₐ[ℂ] VOA.A W := by
  letI := instRingA V
  letI := instAlgebraA V
  letI := instRingA W
  letI := instAlgebraA W
  refine AlgHom.ofLinearMap ((O V).mapQ (O W) j.f j.descends) ?_ ?_
  · exact congrArg (VOA.mk W) j.hom.map_vacuum
  · intro x y
    obtain ⟨a,rfl⟩ := (O V).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (O V).mkQ_surjective y
    change (O V).mapQ (O W) j.f j.descends
      (Amul (zhuRingData_holds V) (VOA.mk V a) (VOA.mk V b)) =
      Amul (zhuRingData_holds W) (VOA.mk W (j.f a)) (VOA.mk W (j.f b))
    rw [Amul_mk,Amul_mk]
    exact congrArg (VOA.mk W) (j.product a b)

theorem algebraMap_mk (x) : j.algebraMap (VOA.mk V x) = VOA.mk W (j.f x) := rfl
end GradedMap

private theorem energy_product (V : VertexOperatorAlgebra B) (u v : B) (n : ℤ) :
    V.L 0 (V.smul u n v) = V.smul u n (V.L 0 v) +
      (V.smul (V.L (-1) u) (n+1) v + V.smul (V.L 0 u) n v) := by
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (LinearMap.congr_fun (V.L0_mode_comm u n) v)

theorem lattice_energy (K L : VOA.IntegralLattice) (ek : K.Even) (el : L.Even)
    (pk : K.PosDef) (pl : L.PosDef) (i : K.carrier →ₗ[ℤ] L.carrier)
    (hi : ∀ a b, L.form (i a) (i b) = K.form a b) (x) :
    latMorph K L i ((latticeVOAGen K ek pk).L 0 x) =
      (latticeVOAGen L el pl).L 0 (latMorph K L i x) := by
  let U := latticeVOAGen K ek pk
  let T := latticeVOAGen L el pl
  let f := latMorph K L i
  have hom : IsVOAHom U T f := latMorph_isVOAHom K L i pk pl hi ek el
  let S := LinearMap.eqLocus (f.comp (U.L 0)) ((T.L 0).comp f)
  have top : S = ⊤ := by
    apply Neighbour.exponential_generation K ek pk
    · intro a
      have ha : latChargeGen K a ∈ U.grading (halfNorm K a) := latChargeGen_mem_grading K a
      have hb : f (latChargeGen K a) ∈ T.grading (halfNorm K a) := by
        have eq : halfNorm K a = halfNorm L (i a) := by simp [halfNorm,hi]
        rw [eq]
        unfold f latMorph
        rw [latMorphC_latChargeGen]
        exact Submodule.smul_mem _ _ (latChargeGen_mem_grading L _)
      change f (U.L 0 _) = T.L 0 (f _)
      rw [U.L_zero_grading _ ha,T.L_zero_grading _ hb,map_smul]
    · intro a ha b hb n
      change f (U.L 0 a) = T.L 0 (f a) at ha
      change f (U.L 0 b) = T.L 0 (f b) at hb
      change f (U.L 0 (U.smul a n b)) = T.L 0 (f (U.smul a n b))
      rw [energy_product,map_add,map_add,hom.map_smul,hom.map_smul,hom.map_smul,
        hom.map_smul,ha,hb,translation hom,energy_product]
  exact show x ∈ S by rw [top]; trivial

#print axioms GradedMap.algebraMap_mk
#print axioms lattice_energy
end MonsterRoute.Canonical.ZhuTest
