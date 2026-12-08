import Factor
import ShiftLattice

/-! The principal fixed algebra embeds conformally in the shifted lattice VOA.
The common lattice consists of the charges whose phase is one. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.CartanLattices VOA.LatGen

def isometricInclusion (K L : VOA.IntegralLattice.{0}) (i : K.carrier →ₗ[ℤ] L.carrier)
    (pk : K.PosDef) (pl : L.PosDef) (iso : ∀ x y, L.form (i x) (i y) = K.form x y)
    (ek : K.Even) (el : L.Even) (r : K.rank = L.rank) :
    Inclusion (latticeVOAGen K ek pk) (latticeVOAGen L el pl) where
  f := latMorph K L i
  inj := latMorph_injective K L i pk pl iso r
  conformal := latMorph_omega K L i pk pl iso r
  hom := latMorph_isVOAHom K L i pk pl iso ek el

def K : Submodule ℤ triple.carrier where
  carrier := {x | 30 ∣ F diagonal x}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change 30 ∣ F diagonal (x+y)
    rw [map_add]; exact dvd_add hx hy
  smul_mem' := fun t {x} hx => by
    change 30 ∣ F diagonal (t • x)
    rw [map_smul,smul_eq_mul]; exact dvd_mul_of_dvd_right hx _

def common : VOA.IntegralLattice where
  carrier := K
  form := F.compl₁₂ K.subtype K.subtype
  isSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro x y
    exact fsym _ _

theorem common_even : common.Even := fun x => copies_even e8_even 3 (x : K).val
theorem common_pos : common.PosDef := fun x h =>
  copies_pos e8_posDef 3 (x : K).val (fun e => h (Subtype.ext e))

theorem common_rank : common.rank = triple.rank := by
  let f := (LinearMap.lsmul ℤ triple.carrier 30).codRestrict K (by
    intro x
    change 30 ∣ F diagonal ((30:ℤ) • x)
    rw [map_smul,smul_eq_mul]; exact dvd_mul_right _ _)
  have inj : Function.Injective f := by
    intro x y h
    have t : (30:ℤ) • x = (30:ℤ) • y := congrArg Subtype.val h
    exact smul_right_injective _ (by decide : (30:ℤ) ≠ 0) t
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective K.subtype_injective)
    (LinearMap.finrank_le_finrank_of_injective inj)

def intoShift : K →ₗ[ℤ] N :=
  ((LinearMap.lsmul ℤ triple.carrier 30).comp K.subtype).codRestrict N (by
    intro x
    refine ⟨x,0,?_,?_⟩
    · unfold glue
      rw [mul_zero,add_zero]; exact x.property
    · rw [num,zero_smul,add_zero]; rfl)

theorem into_iso (x y : K) : pair (intoShift x) (intoShift y) = F x y := by
  have h := scale (intoShift x) (intoShift y)
  change _ = F ((30:ℤ) • x.val) ((30:ℤ) • y.val) at h
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  linarith

def left := isometricInclusion common triple K.subtype common_pos (copies_pos e8_posDef 3)
  (fun _ _ => rfl) common_even (copies_even e8_even 3) common_rank

def right := isometricInclusion common lattice intoShift common_pos pos into_iso common_even even
  (common_rank.trans ((show triple.rank = 24 from e8_power_rank 3).trans rank.symm))

theorem phase_one (a : triple.carrier) : charVal triple (phase zeta) a = 1 ↔ a ∈ K := by
  have z : orderOf zeta = 30 := (orderOf_injective torus torus_injective zeta).symm.trans shift_period
  change ((zeta ^ F diagonal a : ℂˣ) : ℂ) = 1 ↔ (30:ℤ) ∣ F diagonal a
  have h : ((zeta ^ F diagonal a : ℂˣ) : ℂ) = 1 ↔ zeta ^ F diagonal a = 1 :=
    ⟨fun h => Units.ext h,fun e => by rw [e,Units.val_one]⟩
  rw [h,← orderOf_dvd_iff_zpow_eq_one,z]
  rfl

theorem phase_coord (a : triple.carrier) (v : LatModuleGen triple) :
    coordEα triple a (principalShift v) =
      charVal triple (phase zeta) a • coordEα triple a v := by
  classical
  suffices (coordEα triple a).comp (charLat triple (phase zeta)) =
      charVal triple (phase zeta) a • (coordEα triple a) from LinearMap.congr_fun this v
  refine LinearMap.ext_on_range (latStateGen_span triple) fun q => ?_
  obtain ⟨p,b⟩ := q
  rw [LinearMap.comp_apply,charLat_latStateGen _ _ (copies_pos e8_posDef 3),
    map_smul,LinearMap.smul_apply]
  unfold latStateGen
  rw [coordEα_apply]
  split
  · subst a; rfl
  · simp

theorem in_left (v : (orbifold (Subgroup.zpowers principalShift)).carrier) :
    (forgetFixed principalShift).f v ∈ LinearMap.range left.f := by
  apply (mem_range_latMorph_iff common triple K.subtype common_pos (copies_pos e8_posDef 3)
    (fun _ _ => rfl) common_rank v.val).mpr
  intro a ha
  have ne : charVal triple (phase zeta) a ≠ 1 :=
    fun h => ha ⟨⟨a,(phase_one a).mp h⟩,rfl⟩
  have fix : principalShift v.val = v.val := v.property _ (Subgroup.mem_zpowers _)
  have t := phase_coord a v.val
  rw [fix] at t
  by_contra nz
  exact ne (smul_left_injective ℂ nz (t.symm.trans (one_smul ℂ _).symm))

def fixedInShift : ExtendsFixed principalShift shiftedVOA :=
  right.comp (left.factor (forgetFixed principalShift) in_left)

#print axioms fixedInShift
end MonsterRoute.Neighbour
