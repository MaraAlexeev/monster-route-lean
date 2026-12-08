import FusionLines
import FusionEntry
import AxisModular
import FusionDetect

/-! Apply the finite calculation to the pinned Zhu representation.
Both axis sums use the same representation. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three MonsterRoute.Torsion Matrix Finset AddChar
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {p : ℕ} [Fact p.Prime] {L : Plane p → LWModule U}
    {a : ArrayData L} {D : ModularData U (Plane p)}

theorem Pinned.translation (q : Pinned a D) (s : Spectrum L) (charge : U.centralCharge = 24) :
    D.rep ModularGroup.T = Matrix.diagonal phase := by
  rw [D.rep_T,q.low]
  ext x y
  change (if x = y then modularTEntry U (L x).h else 0) = if x = y then phase x else 0
  split
  · obtain ⟨n,e⟩ := s.residue x.1 x.2 _ (L x).realized
    rw [modularTEntry,e,charge,phase,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n-1,?_⟩
    push_cast
    ring
  · rfl

theorem Pinned.conjugation (q : Pinned a D) (s : Spectrum L) (charge : U.centralCharge = 24) :
    (Matrix.diagonal phase * D.rep ModularGroup.S * Matrix.diagonal phase) * D.rep ModularGroup.S =
      D.rep ModularGroup.S * Matrix.diagonal (fun x => (phase x)⁻¹) := by
  have e := congrArg D.rep modular_word
  simp only [map_mul,q.translation s charge] at e
  have inv : Matrix.diagonal (phase (p := p)) * Matrix.diagonal (fun x => (phase x)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext x
    apply mul_inv_cancel₀
    intro h
    have t : phase x * ZMod.stdAddChar (-(x.1*x.2)) = 1 := by
      unfold phase
      rw [← map_add_eq_mul,add_neg_cancel]
      simp
    rw [h,zero_mul] at t
    exact zero_ne_one t
  conv_rhs => rw [← e,mul_assoc _ (Matrix.diagonal phase),inv,mul_one]

theorem positive_of_spectrum (s : Spectrum L) : Positive L := by
  rintro ⟨i,j⟩ w live le
  obtain ⟨rfl,rfl,_⟩ := s.positive i j w live le
  rfl

theorem normalized (input : HuangAt U (Plane p)) (a : ArrayData L) (sr : StronglyRational U)
    (s : Spectrum L) (charge : U.centralCharge = 24) (sup : Supported L)
    (h : ∀ v : Test U, Realized v.k (fun z => ∑ j, actual a.simple v z 0 j))
    (t : ∀ v : Test U, Realized v.k (fun z => ∑ i, actual a.simple v z i 0)) :
    NormalizedS L := by
  obtain ⟨D,f,w,law⟩ := a.pinned sr
  have q : Pinned a D := ⟨f,w,law⟩
  obtain ⟨unit,vac,d,eig⟩ :=
    (q.fusion_laws input sr (positive_of_spectrum s)).translations sup
  exact q.normalized (split_entry (right_inverse D) unit vac eig
    (q.axis sr (fun j => (0,j)) (by intro j; change (0,0) = (0,j) ↔ j = 0; simp [eq_comm]) h)
    (q.axis sr (fun i => (i,0)) (by intro i; change (0,0) = (i,0) ↔ i = 0; simp [eq_comm]) t)
    _ (q.conjugation s charge))

#print axioms Pinned.translation
#print axioms normalized
end MonsterRoute.Fusion
