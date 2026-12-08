import VirasoroSix
import ZhuFrames

/-! A finite-dimensional question about invariants. Positive modes
one and two generate all the positive Virasoro modes. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA
variable {B : Type} [AddCommGroup B] [Module ℂ B] (V : VertexOperatorAlgebra B)

def invariants (n : ℤ) : Submodule ℂ B where
  carrier := {x | x ∈ V.grading n ∧ ∀ g : Aut V, g x = x}
  zero_mem' := ⟨Submodule.zero_mem _,fun g => g.toLinearEquiv.map_zero⟩
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1,fun g =>
    (g.toLinearEquiv.map_add _ _).trans (congrArg₂ (· + ·) (ha.2 g) (hb.2 g))⟩
  smul_mem' := fun c _ ha => ⟨Submodule.smul_mem _ c ha.1,fun g =>
    (g.toLinearEquiv.map_smul c _).trans (congrArg (c • ·) (ha.2 g))⟩

def NoFixedPrimary : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 6 → ∀ x ∈ invariants V n, V.L 1 x = 0 → V.L 2 x = 0 → x = 0

theorem fixed_L {n : ℤ} {x} (hx : x ∈ invariants V n) (i : ℤ) :
    V.L i x ∈ invariants V (n-i) := by
  constructor
  · have t := V.smul_mem_grading V.conformal_mem hx.1 (i+1)
    rw [show 2+n-(i+1)-1 = n-i by ring] at t
    exact t
  intro g
  let j := asInclusion g
  exact (j.hom.map_L j.conformal i x).trans (congrArg (V.L i) (hx.2 g))

theorem fixed_descendant (n : ℕ) (le : n ≤ 6) : descendant V n ∈ invariants V n := by
  have a : V.conformalVector ∈ invariants V 2 := ⟨V.conformal_mem,fun g => g.map_omega⟩
  have b : V.L (-1) V.conformalVector ∈ invariants V 3 := by simpa using fixed_L V a (-1)
  have c : V.L (-1) (V.L (-1) V.conformalVector) ∈ invariants V 4 := by simpa using fixed_L V b (-1)
  have d : V.L (-1) (V.L (-1) (V.L (-1) V.conformalVector)) ∈ invariants V 5 := by simpa using fixed_L V c (-1)
  have e : V.L (-2) V.conformalVector ∈ invariants V 4 := by simpa using fixed_L V a (-2)
  interval_cases n <;> simp only [descendant] <;>
    repeat' first | apply Submodule.smul_mem | apply Submodule.add_mem
  · exact ⟨V.vacuum_mem,fun g => g.map_vacuum⟩
  · exact Submodule.zero_mem _
  · exact a
  · exact b
  · exact c
  · exact e
  · exact d
  · simpa using fixed_L V a (-3)
  · simpa using fixed_L V d (-1)
  · simpa using fixed_L V a (-4)
  · simpa using fixed_L V b (-3)
  · simpa using fixed_L V e (-2)

variable [Fintype (Aut V)]

def average (x : B) : B := (196883 / (Fintype.card (Aut V) : ℂ)) •
  ∑ g : Aut V, (asInclusion g).f x

theorem average_fixed {n x} (hx : x ∈ V.grading n) : average V x ∈ invariants V n := by
  refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => (asInclusion g).grade n hx),?_⟩
  intro g
  change (asInclusion g).f _ = _
  rw [average,map_smul,map_sum]
  exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (asInclusion h).f x))

theorem average_L (i : ℤ) (x : B) : V.L i (average V x) = average V (V.L i x) := by
  rw [average,map_smul,map_sum,average]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun g _ =>
    ((asInclusion g).hom.map_L (asInclusion g).conformal i x).symm)

theorem average_vacuum : average V V.vacuum = (196883 : ℂ) • V.vacuum := by
  have nz : (Fintype.card (Aut V) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [average,IsVOAHom.map_vacuum (asInclusion _).hom,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,div_mul_cancel₀ _ nz]

theorem average_smul (c : ℂ) (x : B) : average V (c • x) = c • average V x := by
  simp only [average,map_smul,← Finset.smul_sum]
  rw [smul_comm]

#print axioms fixed_descendant
#print axioms average_fixed
end MonsterRoute.Canonical.ZhuTest
