import MirrorSpectrum
import MirrorEnergy

/-! Build the line grading from the two factor restrictions and
their spectrum. The basis of the weight-zero line is recovered from
the adjoint identifications. Creation supplies the actual vacuum. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open VOA Module Canonical.Subdivision TensorProduct Gluing
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

theorem vacuum_line {V : VertexOperatorAlgebra A} (T : OrdVModule V B)
    (e : A ≃ₗ[ℂ] B)
    (h : ∀ u k v, e (V.smul u k v) = mode (T.YM u) k (e v)) :
    ∀ x ∈ T.weight 0, ∃ c : ℂ, c • e V.vacuum = x := by
  intro x hx
  obtain ⟨u,rfl⟩ := e.surjective x
  have m : u ∈ V.grading 0 := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,Int.cast_zero]
    change V.smul V.conformalVector 1 u = _
    apply e.injective
    rw [h,map_smul]
    exact T.L0_weight 0 _ hx
  rw [V.vacuum_grade,Submodule.mem_span_singleton] at m
  obtain ⟨c,rfl⟩ := m
  exact ⟨c,(map_smul e _ _).symm⟩

theorem unique_line {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
    {x v : M} (h : S ≤ ℂ ∙ x) (m : v ∈ S) (nz : v ≠ 0) : S = ℂ ∙ v := by
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (h m)
  have n : c ≠ 0 := fun z => nz (by rw [← e,z,zero_smul])
  refine le_antisymm (h.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← e,inv_smul_smul₀ n]⟩

variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

theorem origin_line {S : AddSubgroup (Label n)} (copy : Canonical.Subdivision.Copy U X L S)
    (D : Packet (family (U := U) L 0) A) (E : End ℂ A)
    (s : Grades.Spectrum (U := U) (block (U := U) L 0))
    (h : Grades.Acts (U := U) (block (U := U) L 0) Grades.even D E)
    {v : A} (m : v ∈ E.eigenspace 0) (nz : v ≠ 0) : E.eigenspace 0 = ℂ ∙ v := by
  have a := origin copy
  unfold parts at a
  rw [show label n 0 0 = (((0:ℤ):ZMod n)+(0:ZMod n),-(0:ZMod n)) by simp [label]] at a
  obtain ⟨e,t⟩ := a
  obtain ⟨g,_,b⟩ := lattice_unit n
  rw [Int.cast_zero,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero] at b
  refine unique_line (Grades.unit_line _ D E s h (e U.V.vacuum) (g (rankOne n).vacuum)
    (vacuum_line _ e t) ?_) m nz
  unfold Grades.lat Grades.even
  rw [ZMod.val_zero,Nat.cast_zero,mul_zero]
  exact vacuum_line _ g b

namespace Analytic.Line
variable (D : Line n A)

abbrev stress (ω : A) (m : ℤ) := mode (D.Y ω) (m+1)

def Vir (ω : A) (c : ℂ) : Prop :=
  ∀ m n : ℤ, ⁅D.stress ω m,D.stress ω n⁆ = ((m:ℂ)-n) • D.stress ω (m+n) +
    (if m+n = 0 then (((m:ℂ)^3-m)/12 * c) • (1:End ℂ A) else 0)

theorem two {v ω : A} {c : ℂ} (vir : D.Vir ω c)
    (create : ∀ x, mode (D.Y x) (-1) v = x ∧ ∀ k : ℤ, 0 ≤ k → mode (D.Y x) k v = 0) :
    ω ∈ (D.stress ω 0).eigenspace ((2:ℤ):ℂ) := by
  have e := LinearMap.congr_fun (vir 0 (-2)) v
  have a : D.stress ω (-2) v = ω := (create ω).1
  have b : D.stress ω 0 v = 0 := (create ω).2 1 (by decide)
  rw [Ring.lie_def,LinearMap.sub_apply,End.mul_apply,End.mul_apply,a,b,map_zero,sub_zero,
    zero_add,ite_eq_right (by decide),add_zero,LinearMap.smul_apply,a] at e
  rw [End.mem_eigenspace_iff,e]
  norm_num

def conformal {S : AddSubgroup (Label n)} (copy : Canonical.Subdivision.Copy U X L S)
    (B : Packet (family (U := U) L 0) A)
    (sector : ∀ i x, D.blocks.p i x = B.inc i (B.proj i x))
    (f : U.A →ₗ[ℂ] A) (g : Lattice.Lat n →ₗ[ℂ] A)
    (r : Restriction (U := U) L 0 B (fun u => mode (D.Y (f u))) (fun b => mode (D.Y (g b))))
    (s : Grades.Spectrum (U := U) (block (U := U) L 0))
    (v : A) (nz : v ≠ 0) (zero : D.blocks.In 0 v) (unit : D.Y v = 1)
    (create : ∀ x, mode (D.Y x) (-1) v = x ∧ ∀ k : ℤ, 0 ≤ k → mode (D.Y x) k v = 0)
    (ω : A) (neutral : D.blocks.In 0 ω)
    (split : ω = f U.V.conformalVector + g (rankOne n).conformalVector)
    (c : ℂ) (vir : D.Vir ω c)
    (translate : ∀ x, D.Y (mode (D.Y ω) 0 x) = deriv (D.Y x))
    (degree : ∀ (a b : ℤ) (x y : A), D.stress ω 0 x = (a:ℂ) • x →
      D.stress ω 0 y = (b:ℂ) • y → ∀ k,
      D.stress ω 0 (mode (D.Y x) k y) = (((a+b-k-1:ℤ):ℂ)) • mode (D.Y x) k y) :
    Conformal D.fields := by
  have h : Grades.Acts (U := U) (block (U := U) L 0) Grades.even B (D.stress ω 0) := by
    have q := restricted_energy 0 B (Crossing.modes D.Y) f g r split
    simp only [zero_add] at q
    exact q
  have m : v ∈ (D.stress ω 0).eigenspace 0 := by
    rw [End.mem_eigenspace_iff,zero_smul]
    exact (create ω).2 1 (by decide)
  exact {
    grading := fun d => (D.stress ω 0).eigenspace d
    internal := Grades.whole _ B _ s h
    finite := fun d => Grades.finite _ _ B _ h d
    positive := Grades.no_negative _ B _ s h
    project := fun i d x hx => by
      change D.blocks.p i x ∈ _
      rw [sector]
      exact Grades.sector _ B _ h i d x hx
    weight := fun x a y b k => End.mem_eigenspace_iff.mpr
      (degree _ _ x y (End.mem_eigenspace_iff.mp a) (End.mem_eigenspace_iff.mp b) k)
    vac := v
    vac_mem := by simpa only [Int.cast_zero] using m
    vac_zero := zero
    vac_grade := by rw [Int.cast_zero];exact origin_line copy B _ s h m nz
    unit := unit
    create := create
    ω := ω
    stress_mem := D.two vir create
    stress_zero := neutral
    charge := c
    vir := vir
    energy := fun _ a => End.mem_eigenspace_iff.mp a
    translate := translate
  }

#print axioms conformal
end Analytic.Line
end MonsterRoute.Reflection.Single
end
