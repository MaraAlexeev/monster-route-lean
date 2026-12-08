import CurrentCartan
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie
open LieAlgebra Module
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable (K : VOA.IntegralLattice.{0}) (ev : K.Even) (pd : K.PosDef)
local notation "R" => Root K pd
local notation "V" => V1 K ev pd
local notation "E" => eV K ev pd
local notation "H" => hV K ev pd


def torusSpace := Submodule.span ℂ (Set.range H)

theorem torus_comm {u v : V} (hu : u ∈ torusSpace K ev pd) (hv : v ∈ torusSpace K ev pd) :
    ⁅u,v⁆ = 0 := by
  unfold torusSpace at hu hv
  induction hu using Submodule.span_induction with
  | zero => exact zero_lie _
  | add _ _ _ _ h k => rw [add_lie,h,k,add_zero]
  | smul _ _ _ h => rw [smul_lie,h,smul_zero]
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | zero => exact lie_zero _
    | add _ _ _ _ h k => rw [lie_add,h,k,add_zero]
    | smul _ _ _ h => rw [lie_smul,h,smul_zero]
    | mem v hv =>
      obtain ⟨b,rfl⟩ := hv
      exact hV_hV K ev pd a b

def latticeCartan : LieSubalgebra ℂ V where
  toSubmodule := torusSpace K ev pd
  lie_mem' := fun hu hv => (torus_comm K ev pd hu hv).symm ▸ (torusSpace K ev pd).zero_mem

local notation "T" => latticeCartan K ev pd

theorem torus_mem (a : R) : H a ∈ T := Submodule.subset_span (Set.mem_range_self a)

theorem torus_eigen (a : R) {u : V} (hu : u ∈ T) : ∃ c : ℂ, ⁅u,E a⁆ = c • E a := by
  change u ∈ Submodule.span ℂ (Set.range H) at hu
  induction hu using Submodule.span_induction with
  | zero => exact ⟨0,by rw [zero_lie,zero_smul]⟩
  | add _ _ _ _ h k =>
    obtain ⟨c,h⟩ := h
    obtain ⟨d,k⟩ := k
    exact ⟨c+d,by rw [add_lie,h,k,add_smul]⟩
  | smul b _ _ h =>
    obtain ⟨c,h⟩ := h
    exact ⟨b*c,by rw [smul_lie,h,smul_smul]⟩
  | mem u hu =>
    obtain ⟨b,rfl⟩ := hu
    exact ⟨_,hV_eV K ev pd b a⟩

def rootPart (a : R) : V →ₗ[ℂ] HeisenbergN.FockN (K.rank) :=
  (coordEα K a.val).comp ((latticeVOAGen K ev pd).grading 1).subtype

theorem root_part_torus (a : R) {u : V} (hu : u ∈ T) : rootPart K ev pd a u = 0 := by
  have nz : a.val ≠ 0 := by
    intro e
    have t := root_form a
    simp [e] at t
  change u ∈ Submodule.span ℂ (Set.range H) at hu
  induction hu using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,add_zero]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]
  | mem u hu =>
    obtain ⟨b,rfl⟩ := hu
    change coordEα K a.val (latStateGen K _ 0) = 0
    rw [LatGen.coordEα_latStateGen,ite_eq_right nz]

theorem root_part_sum (a : R) (c : R → ℂ) :
    rootPart K ev pd a (∑ b, c b • E b) = c a • (1 : HeisenbergN.FockN K.rank) := by
  rw [map_sum,Finset.sum_eq_single a]
  · rw [map_smul]
    change c a • coordEα K a.val (latStateGen K 1 a.val) = _
    rw [LatGen.coordEα_latStateGen,ite_eq_left rfl]
  · intro b _ ne
    rw [map_smul]
    change c b • coordEα K a.val (latStateGen K 1 b.val) = _
    rw [LatGen.coordEα_latStateGen,ite_eq_right (fun e => ne (Subtype.ext e.symm)),smul_zero]
  · simp

variable (gen : RootsGenerate K)
include gen in
theorem split_current (x : V) :
    ∃ (c : R → ℂ) (u : V), u ∈ T ∧ x = (∑ b, c b • E b) + u := by
  have t : x ∈ Submodule.span ℂ (Set.range E ∪ Set.range H) := by
    rw [span_eV_hV ev gen]; trivial
  rw [Submodule.span_union,Submodule.mem_sup] at t
  obtain ⟨v,h,u,hu,rfl⟩ := t
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨c,u,hu,rfl⟩

theorem act_split (a : R) (c : R → ℂ) {u : V} (hu : u ∈ T) :
    ⁅H a,(∑ b, c b • E b) + u⁆ =
      ∑ b, (c b * (K.form a.val b.val : ℂ)) • E b := by
  rw [lie_add,torus_comm K ev pd (torus_mem K ev pd a) hu,add_zero]
  change ad ℂ V (H a) _ = _
  simp only [map_sum,map_smul,ad_apply,hV_eV,smul_smul]

include gen in
theorem lattice_cartan : (latticeCartan K ev pd).IsCartanSubalgebra := by
  have : IsLieAbelian T :=
    ⟨fun x y => Subtype.ext (torus_comm K ev pd x.property y.property)⟩
  refine ⟨inferInstance,le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨c,u,hu,rfl⟩ := split_current K ev pd gen x
    have z (a : R) : c a = 0 := by
      have t := root_part_torus K ev pd a
        (((latticeCartan K ev pd).mem_normalizer_iff' _).mp hx _ (torus_mem K ev pd a))
      rw [act_split K ev pd a c hu,root_part_sum,root_form] at t
      norm_num at t
      exact t
    simpa only [z,zero_smul,Finset.sum_const_zero,zero_add] using hu
  intro x hx
  exact ((latticeCartan K ev pd).mem_normalizer_iff _).mpr fun _ hy =>
    (latticeCartan K ev pd).lie_mem hx hy

#print axioms lattice_cartan
end MonsterRoute.Periodic
