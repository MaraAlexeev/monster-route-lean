import InvariantPairs
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine AutMonster MonsterAction GriessDictionary SigmaTop
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1200000
local notation "V" => VnatVOA
local notation "W" => leechVOAPlus
local notation "j" => inversionEmbedding
local notation "w" => leechVOAPlus.conformalVector

variable [Fintype (Aut V)]

def meanMap : Vnat →ₗ[ℂ] Vnat where
  toFun := average V
  map_add' := by intros; simp [average,map_add,Finset.sum_add_distrib,smul_add]
  map_smul' := average_smul V

theorem mean_right (g : Aut V) (x : Vnat) : meanMap (g x) = meanMap x := by
  change average V (g x) = average V x
  unfold average
  exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulRight g) (fun h => (asInclusion h).f x))

def meanPair (k : ℤ) : MoonTwo →ₗ[ℂ] MoonTwo →ₗ[ℂ] Vnat where
  toFun x := {
    toFun := fun y => meanMap (VnatVOA.smul x k y)
    map_add' := by intros; rw [Submodule.coe_add,PreVertexAlgebra.smul_add_right,map_add]
    map_smul' := by intros; rw [Submodule.coe_smul,PreVertexAlgebra.smul_smul_right,map_smul]; rfl }
  map_add' := by
    intros; apply LinearMap.ext; intro
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,
      PreVertexAlgebra.smul_add_left,LinearMap.add_apply,map_add]
  map_smul' := by
    intros; apply LinearMap.ext; intro
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_smul,
      PreVertexAlgebra.smul_smul_left,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem mean_plus (k : ℤ) :
    ∃ A B : Vnat, ∀ x ∈ leechVOAPlus.grading 2, ∀ y ∈ leechVOAPlus.grading 2,
      meanMap (inversionEmbedding.f (leechVOAPlus.smul x k y)) = plusForm x y • A +
        (plusForm x w * plusForm y w) • B := by
  obtain ⟨A,B,e⟩ := invariant_pair (meanPair k) (by
    intro g hg x y
    let s := gmatLift ⟨g,hg⟩
    change meanMap (VnatVOA.smul (griessNat (g x)) k (griessNat (g y))) =
      meanMap (VnatVOA.smul (griessNat x) k (griessNat y))
    rw [← show s (griessNat x) = (griessNat (g x) : Vnat) from gmatLift_apply_griessNat ⟨g,hg⟩ x,
        ← show s (griessNat y) = (griessNat (g y) : Vnat) from gmatLift_apply_griessNat ⟨g,hg⟩ y]
    exact (congrArg meanMap ((asInclusion s).hom.map_smul _ k _).symm).trans (mean_right s _))
  refine ⟨A,B,fun x hx y hy => ?_⟩
  let f : Inclusion W V := inversionEmbedding
  rw [show inversionEmbedding.f (leechVOAPlus.smul x k y) = VnatVOA.smul (f.f x) k (f.f y) from f.hom.map_smul x k y,← natForm_untwisted,← natForm_untwisted,← natForm_untwisted]
  exact e ⟨inversionEmbedding.f x,f.grade 2 hx⟩ ⟨inversionEmbedding.f y,f.grade 2 hy⟩

#print axioms mean_plus
end MonsterRoute.Canonical.ZhuTest
