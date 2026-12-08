import Classes
import CharacterBound
import VOA.Modularity.ZhuModularityCanonical

/-! The low-charge obstruction via Zhu modularity. We use the pinned
version with the adjoint as the single module, so its character is
literally the character used in the real inequality. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VHat VOA.VHat.DLM3

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def adj (sr : StronglyRational V) : IrrModule V where
  carrier := A
  isMod := adjointModule V
  irreducible := (isSimple_iff_adjointModule_isIrreducible V).mp sr.simple

theorem scalar_law (sr : StronglyRational V) (hol : Holomorphic V) :
    ∃ c : ℂ, ∀ τ : UpperHalfPlane,
      Thermal.Z V (ModularGroup.S • τ) = c * Thermal.Z V τ := by
  have : Finite (Φ V) := hol.1.finitelyManyIrred
  obtain ⟨D,f,h,law⟩ := zhuModularity_pinned_of_C2Cofinite_voaPBW
    (fun _ : Unit => adj V sr) (fun _ => 0) sr.c2Cofinite
    (VOA.Huang.ZhuSemisimple.isSemisimpleRing_A_of_admissiblyRational
      (voaPBWBottomProjection (parabolicRepOfAMod V (regularAMod V))) sr.rational)
    (by rw [hol.2]; rfl)
    (fun _ => hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero)
    (fun j k ne => (ne (Subsingleton.elim j k)).elim)
  refine ⟨D.rep ModularGroup.S () (),fun τ => ?_⟩
  have t := law ModularGroup.S 0 V.vacuum (vacuum_mem_sqWeightSpace_zero V) () τ
  rw [f,h,pow_zero,one_mul,Fintype.sum_unique] at t
  simp only [traceFun,torusOnePoint_vacuum,torusPartition] at t
  exact t

theorem low_currents (X : Obj) (good : Good X)
    (charge : X.V.centralCharge = 8 ∨ X.V.centralCharge = 16) : ¬ X.quiet := by
  have law := scalar_law X.V good.2.1 good.2.2
  rcases charge with c | c
  · exact Thermal.low_of_scalar X.V good.2.1 law 1 (by decide) (by rw [c]; norm_num)
  · exact Thermal.low_of_scalar X.V good.2.1 law 2 (by decide) (by rw [c]; norm_num)

#print axioms scalar_law
#print axioms low_currents
end MonsterRoute.Canonical
