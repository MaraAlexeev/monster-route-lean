import PrimaryTrace

/-! Holomorphic one-point inversion at arbitrary charge. Evaluating
the vacuum at the fixed point removes the scalar in every square weight. -/
noncomputable section
namespace MonsterRoute.Canonical
open scoped MatrixGroups
open VOA VOA.VHat VOA.VHat.DLM3 VOA.Moonshine UpperHalfPlane Thermal

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem insertion_S (sr : StronglyRational V) (hol : Holomorphic V)
    (k : ℕ) (v : A) (hv : v ∈ sqWeightSpace V (k:ℂ)) (τ : ℍ) :
    insertion V v (ModularGroup.S • τ) =
      autFactor ModularGroup.S τ ^ k * insertion V v τ := by
  have : Finite (Φ V) := hol.1.finitelyManyIrred
  obtain ⟨D,f,h,law⟩ := zhuModularity_pinned_of_C2Cofinite_voaPBW
    (fun _ : Unit => adj V sr) (fun _ => 0) sr.c2Cofinite
    (VOA.Huang.ZhuSemisimple.isSemisimpleRing_A_of_admissiblyRational
      (voaPBWBottomProjection (parabolicRepOfAMod V (regularAMod V))) sr.rational)
    (by rw [hol.2]; rfl)
    (fun _ => hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero)
    (fun j l ne => (ne (Subsingleton.elim j l)).elim)
  let i := imAxis 1 one_pos
  have nz : Z V i ≠ 0 :=
    qEvalAt_gradedDim_ne_zero _ _ (hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero)
      1 one_pos (Thermal.summable V sr 1 one_pos)
  have fixed : ModularGroup.S • i = i := by
    simpa [i] using reciprocal 1 one_pos
  have vac := law ModularGroup.S 0 V.vacuum (vacuum_mem_sqWeightSpace_zero V) () i
  rw [f,h,pow_zero,one_mul,Fintype.sum_unique,fixed] at vac
  simp only [traceFun,torusOnePoint_vacuum,torusPartition] at vac
  change Z V i = D.rep ModularGroup.S () () * Z V i at vac
  have one : D.rep ModularGroup.S () () = 1 :=
    mul_right_cancel₀ nz (vac.symm.trans (one_mul _).symm)
  have t := law ModularGroup.S k v hv () τ
  rw [f,h,Fintype.sum_unique,one,one_mul] at t
  exact t

#print axioms insertion_S
end MonsterRoute.Canonical
