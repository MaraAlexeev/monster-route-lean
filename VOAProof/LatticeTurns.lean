import RationalTurns

/-! Lifting algebraic conjugacy from the integral lattice. The
conjugating map need only preserve the lattice form. All freedom in
choosing a lift disappears by character conjugacy. -/
noncomputable section
namespace MonsterRoute.Canonical.Lifts
open VOA VOA.LatGen VOA.Moonshine Fractional
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "Λ" => leech.carrier
local notation "G" => Aut leechVOA
local notation "O" => (Λ ≃ₗ[ℤ] Λ)
variable {g h : G}

def Isometry (u : O) : Prop := ∀ a b, leech.form (u a) (u b) = leech.form a b

def SameLatticeTurn (s t : O) : Prop :=
  ∃ k : ℕ, k.Coprime (orderOf s) ∧ ∃ u : O, Isometry u ∧ u * s^k = t * u

theorem lift_isometry {u : O} (iso : Isometry u) : ∃ v : G, action v = u := by
  let v := ConwayNorton.M8.latMorphAut u.toLinearMap iso u.surjective
  refine ⟨v,LinearEquiv.ext fun a => image_spec v ?_⟩
  change latMorph leech leech u.toLinearMap (latStateGen leech 1 a) ∈ chargeSec leech (u a)
  rw [latMorph_latStateGen]
  exact Submodule.smul_mem _ _ (mem_chargeSec leech _ _)

theorem free_power (free : Free g) (pn : 1 < orderOf g) {k : ℕ}
    (c : k.Coprime (orderOf g)) : Free (g^k) := by
  obtain ⟨b,hb⟩ := undo_unit pn c (pow_orderOf_eq_one g)
  intro a ha
  apply free a
  rw [← hb]
  clear hb
  induction b with
  | zero => exact image_one _
  | succ b ih => rw [pow_succ',image_mul,ih,ha]

theorem lift_turn (free : Free g) (pn : 1 < orderOf g)
    (t : SameLatticeTurn (action g) (action h)) : SameTurn g h := by
  obtain ⟨k,c,u,iso,eq⟩ := t
  rw [← exact_order free] at c
  obtain ⟨v,rfl⟩ := lift_isometry iso
  have match' : action (g^k) = action (v⁻¹ * h * v) := by
    rw [map_pow,map_mul,map_mul,map_inv,mul_assoc,← eq,← mul_assoc,inv_mul_cancel,one_mul]
  obtain ⟨w,hw⟩ := same_lift (free_power free pn c) match'
  have e : w * g^k = (v⁻¹ * h * v) * w := by
    ext x
    exact hw x
  exact ⟨k,c,v*w,by rw [mul_assoc,e,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_inv_cancel,one_mul,mul_assoc]⟩

theorem turn_iff (free : Free g) (pn : 1 < orderOf g) :
    SameLatticeTurn (action g) (action h) ↔ SameTurn g h := by
  refine ⟨lift_turn free pn,?_⟩
  rintro ⟨k,c,u,eq⟩
  refine ⟨k,(exact_order free) ▸ c,action u,pairing u,?_⟩
  rw [← map_pow,← map_mul,← map_mul,eq]

/-- Once one move has removed the currents, every move associated
with the same algebraic lattice class has exactly its destination. -/
theorem class_destination {Y : Obj} (hy : Good Y) (q : Y.quiet)
    {e : ExtendsFixed g Y.V} {n : ℕ} (cy : Cyclic n e)
    (t : SameLatticeTurn (action g) (action h)) :
    targets h (orderOf h) = {point Y} := by
  have pn : 1 < orderOf g := cy.2.1.symm ▸ cy.1
  have a := lift_turn (free_of_quiet e q) pn t
  rw [← a.order,← a.targets_eq,cy.2.1]
  have mem : point Y ∈ targets g n := ⟨Y,hy,rfl,e,cy⟩
  exact Set.Subset.antisymm (fun _ m => one_destination Y q cy m mem)
    (Set.singleton_subset_iff.mpr mem)

#print axioms lift_isometry
#print axioms turn_iff
#print axioms class_destination
#check class_destination
end MonsterRoute.Canonical.Lifts
