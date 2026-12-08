import OppositeCurrents
import Killing24
import ChargeReflection

/-! A charged current supplies its own partner. Decompose a witness
to nondegeneracy into joint charge vectors. Only the opposite charge
can have a nonzero second pole with the original current. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

def Charged (h k x : W.grading 1) : Prop :=
  (∃ a : ℂ, ⁅h,x⁆ = a • x) ∧ (∃ b : ℂ, ⁅k,x⁆ = b • x)

private theorem opposite_eigen {u e f : W.grading 1} {a b : ℂ}
    (he : ⁅u,e⁆ = a • e) (hf : ⁅u,f⁆ = b • f)
    (nz : W.smul e 1 f ≠ 0) : b = -a := by
  have hv : W.smul e 1 f ∈ W.grading 0 := W.smul_mem_grading e.property f.property 1
  rw [W.vacuum_grade,Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  have t : W.smul (⁅u,e⁆ : W.grading 1) 1 f + W.smul e 1 (⁅u,f⁆ : W.grading 1) = 0 :=
    (zeroMode_one_leibniz (W := W) u 1 e f).symm.trans (by
      rw [← hc,map_smul,zeroMode_one_vacuum,smul_zero])
  rw [he,hf] at t
  change W.smul (a • e.val) 1 f + W.smul e 1 (b • f.val) = 0 at t
  rw [W.smul_smul_left,W.smul_smul_right,← add_smul] at t
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (smul_eq_zero.mp t).resolve_right nz)

theorem opposite_partner (sr : StronglyRational W) (h k e : W.grading 1)
    (sp : Submodule.span ℂ {x | Charged h k x} = ⊤)
    (ne : e ≠ 0) (he : ⁅h,e⁆ = (2:ℂ) • e) (ke : ⁅k,e⁆ = 0) :
    ∃ f : W.grading 1, ⁅h,f⁆ = (-2:ℂ) • f ∧ ⁅k,f⁆ = 0 ∧ W.smul e 1 f ≠ 0 := by
  obtain ⟨p,pair,_,nd⟩ := pairing_exists W sr
  obtain ⟨y,ny⟩ := nd e ne
  have ex : ∃ f, Charged h k f ∧ p e f ≠ 0 := by
    by_contra! all
    have le : Submodule.span ℂ {x | Charged h k x} ≤ LinearMap.ker (p e) :=
      Submodule.span_le.mpr (fun x hx => all x hx)
    exact ny (le (show y ∈ Submodule.span ℂ {x | Charged h k x} by rw [sp]; trivial))
  obtain ⟨f,⟨⟨a,ha⟩,b,hb⟩,nz⟩ := ex
  have n : W.smul e 1 f ≠ 0 := by
    rw [pair]
    exact smul_ne_zero nz sr.toStronglyFinite.vacuum_ne_zero
  rw [opposite_eigen he ha n] at ha
  rw [opposite_eigen (a := 0) (by simpa using ke) hb n,neg_zero,zero_smul] at hb
  exact ⟨f,ha,hb,n⟩

#print axioms opposite_partner
end MonsterRoute.Reflection
