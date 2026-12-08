import ZeroReading
import PrimeLevels

/-! Recognition from the source twist alone. Choose any occupied
integral weight, any vector there and any normalized reading.
Only the energy-preserving modes have to agree in Moonshine. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Module
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
  {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} (T : TwistedModule g n M)

def readInMoon (d : ℤ) (x : M) (f : M →ₗ[ℂ] ℂ) : Prop :=
  ∃ (z : Aut VnatVOA) (a : ℂ) (J : FixedCopy (fixedTheory g) z)
    (y : Vnat) (q : Vnat →ₗ[ℂ] ℂ),
    z^n = 1 ∧ IsPrimitiveRoot a n ∧ y ∈ part z a ∧ y ∈ VnatVOA.grading d ∧ q y = 1 ∧
    ∀ b : ℤ, ∀ u ∈ (fixedTheory g).grading b,
      f (firstModes T u (b-1) x) = q (VnatVOA.smul (J.j.f u) (b-1) y)

variable {Y : Obj} {z : Aut Y.V} {a : ℂ}
  (D : Presentation (fixedTheory g) (firstModes T) (integral T) n z a)

include D in
theorem lift_level {d : ℤ} {x} (hx : x ∈ T.weight (d:ℂ)) :
    ∃ v ∈ part z a, v ∈ Y.V.grading d ∧ D.p v = x := by
  obtain ⟨v,hv,rfl⟩ := D.onto x (Submodule.mem_iSup_of_mem d hx)
  refine ⟨v,hv,?_,rfl⟩
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  change Y.V.smul Y.V.conformalVector 1 v = (d:ℂ) • v
  apply sub_eq_zero.mp
  apply D.inj
  · rw [mem,map_sub,z.map_smul',z.map_omega,map_smul,mem.mp hv,smul_sub,
      smul_comm a (d:ℂ),PreVertexAlgebra.smul_smul_right]
  · rw [map_sub,← D.base.j.conformal,D.intertwine,firstModes,mul_one,map_smul]
    exact sub_eq_zero.mpr (T.L0_weight _ _ hx)

theorem reading_iff (hy : Good Y) (use : usesFirst T Y) {d : ℤ} {x}
    (hx : x ∈ T.weight (d:ℂ)) (f : M →ₗ[ℂ] ℂ) (norm : f x = 1) :
    readInMoon T d x f ↔ point Y = moonPoint := by
  obtain ⟨z,a,⟨D⟩⟩ := use
  obtain ⟨v,hv,grade,rfl⟩ := lift_level T (Y := Y) D hx
  have eq := D.base.same_coefficient_iff (W := VnatVOA) hy.2.1 moon_good.2.1 D.hn D.period D.primitive
    hv grade (f.comp D.p) norm
  rw [show moonPoint = point (pack VnatVOA) from rfl,same]
  constructor
  · rintro ⟨w,b,J,y,q,per,pr,ph,gr,one,read⟩
    obtain ⟨k,hk,p,fix⟩ := relabel D.pos per D.primitive pr
    let K : FixedCopy (fixedTheory g) (w^k) := ⟨J.j,fun t => (fix t).trans (J.range t)⟩
    apply eq.mp
    refine ⟨_,K,y,q,p,
      mem.mpr (by rw [power ph,hk]),gr,one,?_⟩
    intro i u hu
    rw [LinearMap.comp_apply,D.intertwine]
    exact read i u hu
  · intro iso
    obtain ⟨w,J,y,q,per,ph,gr,one,read⟩ := eq.mpr iso
    refine ⟨w,a,J,y,q,per,D.primitive,ph,gr,one,fun i u hu => ?_⟩
    simpa only [LinearMap.comp_apply,D.intertwine] using read i u hu

#print axioms reading_iff
#check reading_iff
end MonsterRoute.Canonical
