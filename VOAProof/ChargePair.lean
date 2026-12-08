import GroundPropagation

/-! A leading product at charge a+b is detected by the product of
the two ground operators. No choice of projective cocycle is needed. -/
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

theorem current_block {u} (hu : u ∈ (V).grading 1) : u ∈ bigr (1,0) := by
  rw [show (1:ℤ) = 1-wt 0 by rw [halfNorm_zero,sub_zero]]
  apply Triplet.mem_bigradα_of_grading_of_charge
  · exact hu
  · rw [leechVOA_grading_one] at hu
    obtain ⟨p,_,rfl⟩ := hu
    exact mem_chargeSec leech 0 p

theorem bare_charged (a : Λ) : Charged V (E a) := by
  intro u hu
  obtain ⟨f,h⟩ := Lifts.spectrum hu
  refine ⟨⟨f a,h a _ (mem_chargeSec leech a _)⟩,fun k pos => ?_⟩
  have t := Twist.block_product (current_block hu) (Twist.bare a) k
  rw [halfNorm_zero,zero_add,zero_add,bigradα_eq_bot_of_neg L a (by omega),Submodule.mem_bot] at t
  exact t

def ground (a : Λ) := op D (E a) ((wt a-1)*N)
def productRead (a b : Λ) := read D (ground D a (ground D b (tuple D)))
def chargeRead (a : Λ) := read D (ground D a (tuple D))

omit [Fintype I] in
theorem pair_base (pos : 0 < N) (per : g^N = 1) (a b : Λ) (S : Submodule ℂ (I → ℂ))
    (h : productRead D a b ∈ S) : ground D b (tuple D) ∈ invisible D (E a) S := by
  apply (invisible_iff D).mpr
  intro k
  by_cases eq : k = (wt a-1)*N
  · subst k; exact h
  have zero : read D (op D (E a) k (ground D b (tuple D))) = 0 := by
    funext i
    let s := D i
    have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have t := shifts s.twist pos per (Twist.bare_grade b) s.mem ((wt b-1)*N)
    rw [show s.w + (wt b:ℂ) - (((wt b-1)*(N:ℤ):ℤ):ℂ)/N - 1 = s.w by
      push_cast; field_simp; ring] at t
    have ne : s.w + (wt a:ℂ) - k/N - 1 ≠ s.w := by
      intro e
      have l : (k:ℂ)/N = (wt a:ℂ)-1 := by linear_combination -e
      exact eq (by exact_mod_cast (div_eq_iff nz).mp l)
    exact (congrArg s.functional (off_projection _ (shifts s.twist pos per (Twist.bare_grade a) t k) ne)).trans (map_zero _)
  rw [zero]; exact S.zero_mem

theorem pair_lead (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g)
    (a b : Λ) (S : Submodule ℂ (I → ℂ)) (h : productRead D a b ∈ S) :
    chargeRead D (a+b) ∈ S := by
  obtain ⟨F⟩ := leech_frame
  obtain ⟨G,r,ph⟩ := eigenframe F pos per free
  have t := propagate D G r ph pos per leech_good.2.1 leech_good.2.2 leechVOA_centralCharge
    (bare_charged a) (bare_charged b) (Twist.bare_grade b) S (pair_base D pos per a b S h)
  let k := (wt (a+b)-1)*N
  have m : read D (stateMap D k (tuple D) ((V).smul (E a) (-(leech.form a b)-1) (E b))) ∈ S :=
    iterate D pos per (E a) (E b) (tuple D) (S.comap (read D))
      (fun p q => (invisible_iff D).mp (t q) p) _ _
  rw [show (V).smul (E a) (-(leech.form a b)-1) (E b) = leech.latticeCocycle a b • E (a+b)
    from smul_latChargeGen L leech_even leech_posDef _ _,map_smul,map_smul] at m
  exact (S.smul_mem_iff (VOA.LatGen.latticeCocycle_ne_zero L a b)).mp m

#print axioms pair_lead
end MonsterRoute.Fractional
