import Start
import VOA.Moonshine.LatticeMorph
import VOA.Moonshine.PlusWeightOne

/-! Actual lattice VOAs have nonzero currents and infinitely many automorphisms
in positive rank. The action on a single basis charge separates all complex units. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine
open HeisenbergN MvPolynomial

variable (L : VOA.IntegralLattice.{0})

theorem state_ne {q : FockN (rank L)} (hq : q ≠ 0) (x : L.carrier) :
    latStateGen L q x ≠ 0 := by
  intro h
  have t : coordEα L x (latStateGen L q x) = q := by
    rw [latStateGen, coordEα_apply, ite_eq_left rfl]
  rw [h, map_zero] at t
  exact hq t.symm

theorem lattice_current (ev : L.Even) (pd : L.PosDef) (hr : 0 < rank L) :
    (latticeVOAGen L ev pd).grading 1 ≠ ⊥ := by
  let i : ℕ × Fin (rank L) := (0, ⟨0,hr⟩)
  let p : FockN (rank L) := X i
  have hp : p ∈ gradingWN (rank L) 1 := by
    have h := isWeightedHomogeneous_X ℂ (weightFnN (r := rank L)) i
    rw [weightFnN_apply] at h
    exact h
  have hb : latStateGen L p 0 ∈ bigradα L (1,0) := by
    refine Submodule.mem_map.mpr ⟨p,?_,rfl⟩
    change p ∈ gradingZN (rank L) 1
    rw [gradingZN_of_nonneg (by norm_num)]
    exact hp
  have hm : latStateGen L p 0 ∈ (latticeVOAGen L ev pd).grading 1 := by
    have h := bigradα_le_gradingLatGen L 1 0 hb
    rw [halfNorm_zero, add_zero] at h
    exact h
  intro hz
  rw [hz,Submodule.mem_bot] at hm
  exact state_ne L (X_ne_zero i) 0 hm

def character (i : Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ L.carrier))) (z : ℂˣ) : L.carrier →+ Additive ℂˣ where
  toFun x := Additive.ofMul (z ^ ((latticeBasis L).repr x i))
  map_zero' := by simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, zpow_zero]; rfl
  map_add' x y := by rw [map_add, Finsupp.add_apply, zpow_add]; rfl

theorem character_basis (i : Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ L.carrier))) (z : ℂˣ) :
    charVal L (character L i z) (latticeBasis L i) = (z : ℂ) := by
  simp [charVal, character, Module.Basis.repr_self]

theorem distinct_characters (ev : L.Even) (pd : L.PosDef) (i : Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ L.carrier))) :
    Function.Injective (fun z => charAut L (character L i z) ev pd) := by
  intro z w eq
  let a := latticeBasis L i
  have h := congrArg (fun g : Aut (latticeVOAGen L ev pd) => g (latStateGen L 1 a)) eq
  change charLat L (character L i z) (latStateGen L 1 a) =
    charLat L (character L i w) (latStateGen L 1 a) at h
  rw [charLat_latStateGen L _ pd, charLat_latStateGen L _ pd] at h
  unfold a at h
  rw [character_basis,character_basis] at h
  exact Units.ext (smul_left_injective ℂ (state_ne L one_ne_zero _) h)

theorem lattice_infinite (ev : L.Even) (pd : L.PosDef) (hr : 0 < rank L) :
    Infinite (Aut (latticeVOAGen L ev pd)) := by
  have r : latRank L = rank L := by
    have h := Module.finrank_eq_card_basis (latticeBasis L)
    simpa [latRank,rank] using h.symm
  let u : ℕ → ℂˣ := fun n => Units.mk0 (n+1 : ℂ) (Nat.cast_add_one_ne_zero n)
  have hu : Function.Injective u := by
    intro a b h
    have k : (a:ℂ)+1 = (b:ℂ)+1 := congrArg (fun x : ℂˣ => (x:ℂ)) h
    exact_mod_cast add_right_cancel k
  let i : Fin (latRank L) := ⟨0,by omega⟩
  exact Infinite.of_injective _ ((distinct_characters L ev pd i).comp hu)

theorem leech_nonzero : leechVOA.grading 1 ≠ ⊥ :=
  lattice_current leech leech_even leech_posDef (by rw [leech_rank]; decide)

theorem leech_infinite : Infinite (Aut leechVOA) :=
  lattice_infinite leech leech_even leech_posDef (by rw [leech_rank]; decide)

theorem start_infinite (m : ℕ) (hm : 0 < m) : Infinite (Aut (start m)) :=
  lattice_infinite _ _ _ (by rw [e8_power_rank]; omega)

theorem inversion_period : orderOf leechTheta = 2 := by
  exact orderOf_eq_prime_iff.mpr ⟨by rw [pow_two]; exact leechTheta_sq, leechTheta_ne_one⟩

#print axioms lattice_current
#print axioms lattice_infinite
#print axioms leech_nonzero
#print axioms leech_infinite
#print axioms start_infinite
#print axioms inversion_period
end MonsterRoute
