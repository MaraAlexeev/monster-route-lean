import MomentumTranslation

/-! Two coordinates on a sector. On the E₈ side translate the common
lattice by −31j times a root of height one. On the Leech side translate
by the corresponding vector with the Weyl displacement included.
The full oscillator spaces travel with their momenta. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open scoped TensorProduct
open VOA.Moonshine VOA.IntegralLattice

abbrev Shared := LatModuleGen common

def origin (j : ℕ) : triple.carrier := (-31*(j:ℤ)) • testRoot

def displaced (j : ℕ) : lattice.carrier :=
  ⟨num (origin j) j,origin j,j,by
    unfold glue origin
    rw [map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
    convert dvd_zero (30:ℤ) using 1; ring,rfl⟩

theorem pairing (j : ℕ) (a : K) :
    30 * pair (intoShift a) (displaced j) =
      30 * F a.val (origin j) + j * F diagonal a.val := by
  have h := scale (intoShift a) (displaced j)
  change _ = F ((30:ℤ) • a.val) (num (origin j) j) at h
  simp only [num,map_smul,LinearMap.smul_apply,map_add,smul_eq_mul,fsym a.val diagonal] at h
  linarith

def fromLeft (j : ℕ) : Shared →ₗ[ℂ] FockSpace :=
  (translate triple (origin j)).toLinearMap.comp left.f

def fromRight (j : ℕ) : Shared →ₗ[ℂ] LatModuleGen leech :=
  intoLeech.f.comp ((translate lattice (displaced j)).toLinearMap.comp right.f)

theorem left_inj (j : ℕ) : Function.Injective (fromLeft j) :=
  (translate triple (origin j)).injective.comp left.inj

theorem right_inj (j : ℕ) : Function.Injective (fromRight j) :=
  intoLeech.inj.comp ((translate lattice (displaced j)).injective.comp right.inj)

theorem left_range (j : ℕ) : LinearMap.range (fromLeft j) = glued j := by
  ext x
  obtain ⟨v,rfl⟩ := (translate triple (origin j)).surjective x
  have iff (b : triple.carrier) : glue (b + origin j) j ↔ b ∈ Set.range K.subtype := by
    change _ ↔ b ∈ LinearMap.range K.subtype
    rw [Submodule.range_subtype]
    change 30 ∣ F diagonal (b + origin j) + 31*j ↔ 30 ∣ F diagonal b
    rw [map_add,origin,map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
    ring_nf
  have range : translate triple (origin j) v ∈ LinearMap.range (fromLeft j) ↔
      v ∈ LinearMap.range left.f :=
    ⟨fun ⟨u,h⟩ => ⟨u,(translate triple (origin j)).injective h⟩,
     fun ⟨u,h⟩ => ⟨u,congrArg (translate triple (origin j)) h⟩⟩
  rw [range,mem_glued]
  change v ∈ LinearMap.range (latMorph common triple K.subtype) ↔ _
  rw [mem_range_latMorph_iff common triple K.subtype common_pos (copies_pos e8_posDef 3)
    (fun _ _ => rfl) common_rank]
  constructor
  · intro h b
    obtain ⟨d,rfl⟩ := (Equiv.addRight (origin j)).surjective b
    change ¬ glue (d + origin j) j → coordEα triple (d + origin j) _ = 0
    rw [iff,translate_coord]
    exact fun ne => by rw [h d ne,smul_zero]
  · intro h b ne
    have m := h (b + origin j) (mt (iff b).mp ne)
    rw [translate_coord] at m
    exact (smul_eq_zero.mp m).resolve_left (latticeCocycle_ne_zero _ _ _)

theorem displaced_phase {i : ℕ} (le : i ≤ 30) :
    charVal lattice dualPhase (displaced (30-i)) = ((zeta : ℂ)⁻¹)^i := by
  have z : zeta ^ (30:ℕ) = 1 :=
    ((orderOf_injective torus torus_injective zeta).symm.trans shift_period) ▸ pow_orderOf_eq_one zeta
  change ((zeta ^ F (num (origin (30-i)) (30-i : ℕ)) testRoot : ℂˣ) : ℂ) = _
  rw [num,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair,
    mul_one,zpow_add,zpow_mul,show zeta ^ (30:ℤ) = 1 from z,one_zpow,one_mul,
    Int.natCast_sub le,zpow_sub,show zeta ^ ((30:ℕ):ℤ) = 1 from z,one_mul,
    zpow_natCast,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,inv_pow]

theorem translate_dual (a : lattice.carrier) (v) :
    dualShift (translate lattice a v) =
      charVal lattice dualPhase a • translate lattice a (dualShift v) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_coordEα
  intro b
  obtain ⟨d,rfl⟩ := (Equiv.addRight a).surjective b
  change coordEα lattice (d+a) _ = 0
  rw [map_sub,dual_coord,translate_coord,map_smul,translate_coord,dual_coord,charVal_add,
    sub_eq_zero,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem right_range {i : ℕ} (le : i ≤ 30) (x) :
    x ∈ LinearMap.range (fromRight (30-i)) ↔ leechDual x = ((zeta : ℂ)⁻¹)^i • x := by
  obtain ⟨w,rfl⟩ := voa_bijective.2 x
  obtain ⟨v,rfl⟩ := (translate lattice (displaced (30-i))).surjective w
  have ne : ((zeta : ℂ)⁻¹)^i ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (zeta_primitive.ne_zero (by decide)))
  rw [leechDual,Inclusion.push_apply,← map_smul,intoLeech.inj.eq_iff,translate_dual,
    displaced_phase le,(smul_right_injective _ ne).eq_iff,
    (translate lattice (displaced (30-i))).injective.eq_iff,dual_fixed]
  exact ⟨fun ⟨u,h⟩ => ⟨u,(translate lattice (displaced (30-i))).injective (intoLeech.inj h)⟩,
    fun ⟨u,h⟩ => ⟨u,congrArg (fun y => intoLeech.f (translate lattice (displaced (30-i)) y)) h⟩⟩

#print axioms pairing
#print axioms left_range
#print axioms right_range
end MonsterRoute.Neighbour
