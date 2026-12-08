import ShiftDelta

/-! The candidate fractional fields, defined on every state.
The mode index is in thirtieths. On a fixed charge, only one
residue class contributes, and oscillator degree cuts off the sum. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

def offset (j : ℕ) (p : Index) : ℤ := j * F diagonal p.2

def block (j : ℕ) (p : Index) :
    bigradα triple p →ₗ[ℂ] (ℤ → End ℂ FockSpace) where
  toFun a k := if 30 ∣ k + offset j p then
    ∑ l ∈ Finset.range (p.1.toNat+1),
      mode ((V).Y (coeff j l a.val)) ((k + offset j p)/30 - l)
    else 0
  map_add' := by
    intro a b
    funext k
    simp only [Submodule.coe_add,map_add,mode_add,Finset.sum_add_distrib,Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro c a
    funext k
    simp only [Submodule.coe_smul_of_tower,map_smul,mode_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp [Finset.smul_sum]

open Classical in
def fields (j : ℕ) : Fields :=
  (DirectSum.toModule ℂ Index _ (block j)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (bigradα triple))
      (bigradα_isInternal triple)).symm.toLinearMap

theorem on_block (j : ℕ) {p : Index} {a} (ha : a ∈ bigradα triple p) :
    fields j a = block j p ⟨a,ha⟩ := by
  classical
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap (bigradα triple))
    (bigradα_isInternal triple)
  let y := DirectSum.lof ℂ Index (fun p => ↥(bigradα triple p)) p ⟨a,ha⟩
  have e : b y = a := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ Index _ (block j) (b.symm a) = _
  rw [show b.symm a = y from (b.symm_apply_eq).mpr e.symm]
  unfold y
  rw [DirectSum.toModule_lof]

theorem at_mode (j : ℕ) {p : Index} {a} (ha : a ∈ bigradα triple p) (n : ℤ) :
    fields j a (30*n-offset j p) =
      ∑ l ∈ Finset.range (p.1.toNat+1), mode ((V).Y (coeff j l a)) (n-l) := by
  rw [on_block j ha]
  simp [block]

theorem triangular (j : ℕ) : Triangular j (fields j) := by
  intro p _ a ha n
  refine ⟨fun l => coeff j (l+1) a,fun l _ => coeff_grade j ha _,fun x => ?_⟩
  rw [show 30*n-j*F diagonal p.2 = 30*n-offset j p from rfl,at_mode j ha,
    Finset.sum_range_succ',LinearMap.add_apply,LinearMap.sum_apply]
  rw [show coeff j 0 = 1 by rw [coeff]]
  simp only [End.one_apply,Nat.cast_zero,sub_zero,PreVertexAlgebra.smul_def]
  exact add_comm _ _

theorem simple (j : ℕ) (S : Submodule ℂ FockSpace)
    (stable : ∀ a k x, x ∈ S → fields j a k x ∈ S) : S = ⊥ ∨ S = ⊤ :=
  irreducible_of_triangular (triangular j) S stable

#print axioms simple
end MonsterRoute.Neighbour.Li
