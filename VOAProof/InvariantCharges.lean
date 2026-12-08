import ChargePair

/-! Ground readings of charges in (g−1)Λ are independent of the
twist and the chosen normalized ground vector. Compare a with g a
in the product with −a. One leading term is the vacuum. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical VOA.LatGen VOA.Moonshine
open VOA.IntegralLattice HeisenbergN
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "V" => leechVOA
local notation "L" => leech
local notation "E" => latChargeGen leech
local notation "Λ" => leech.carrier
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "bigr" => bigradα leech
variable {g : Aut leechVOA} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

omit [Fintype I] in
theorem same_rotation (pos : 0 < N) (per : g^N = 1) (u : LatModuleGen L) (d : ℤ) (x : P) :
    op D (g u) (d*N) x = op D u (d*N) x := by
  let f := stateMap D (d*N) x
  let S := LinearMap.ker (f.comp g.toLinearEquiv.toLinearMap - f)
  have top := split pos per S (by
    intro j v hv
    change f (g v) - f v = 0
    have m := hv
    rw [← phase_eq,mem] at m
    rw [m,map_smul]
    by_cases h : (d*N+j)%(N:ℤ) = 0
    · have t : N ∣ j := by
        apply Int.natCast_dvd_natCast.mp
        apply Int.dvd_of_emod_eq_zero
        rw [Int.add_emod,Int.mul_emod_left,zero_add,Int.emod_emod] at h
        exact h
      rw [((primitive pos).pow_eq_one_iff_dvd _).mpr t,one_smul,sub_self]
    · have z : f v = 0 := funext fun i => LinearMap.congr_fun ((D i).twist.support j v hv _ h) _
      rw [z,smul_zero,sub_self])
  exact sub_eq_zero.mp (show u ∈ S by rw [top]; trivial)

omit [Fintype I] in
theorem vacuum_read : chargeRead D 0 = 1 := by
  funext i
  have h : ground D 0 (tuple D) i = (D i).x := by
    change (D i).twist.YM (V).vacuum ((wt 0-1)*N) (D i).x = _
    simp [halfNorm_zero,(D i).twist.vacuum_YM]
  exact (congrArg (D i).read h).trans (D i).read_self

theorem invariant_charge (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g)
    (a : Λ) : chargeRead D (Lifts.image g a - a) ∈ ℂ ∙ (1 : I → ℂ) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => rw [Subsingleton.elim (chargeRead D _) 0]; exact Submodule.zero_mem _
  | inr h =>
    let S := ℂ ∙ (1 : I → ℂ)
    have t := pair_lead D pos per free a (-a) (ℂ ∙ productRead D a (-a))
      (Submodule.mem_span_singleton_self _)
    rw [add_neg_cancel,vacuum_read,Submodule.mem_span_singleton] at t
    obtain ⟨c,eq⟩ := t
    have nz : c ≠ 0 := by intro z; rw [z,zero_smul] at eq; exact zero_ne_one eq
    have m : productRead D a (-a) ∈ S :=
      Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← eq,inv_smul_smul₀ nz]⟩
    apply pair_lead D pos per free (Lifts.image g a) (-a)
    have rot := same_rotation D pos per (E a) (wt a-1) (ground D (-a) (tuple D))
    rw [Lifts.on_exp] at rot
    have k := congrArg (read D) rot
    change read D (stateMap D _ _ (Lifts.scalar g a • E (Lifts.image g a))) = productRead D a (-a) at k
    rw [map_smul,map_smul] at k
    unfold productRead ground
    rw [Lifts.weight]
    exact (S.smul_mem_iff (Lifts.scalar_ne g a)).mp (k.symm ▸ m)

#print axioms invariant_charge
end MonsterRoute.Fractional
