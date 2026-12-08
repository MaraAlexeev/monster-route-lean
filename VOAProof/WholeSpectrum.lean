import BlockDecomposition

/-! The common period in the energy formula is exact. A power
fixing every current fixes each lattice charge, and a fixed-point-free
lift has the same order as its lattice action. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

open VOA.LatGen Module
open scoped Classical

def angles (r : Axis → ℕ) : Multiset ℕ := Finset.univ.val.map r
def common (ds : List ℕ) : ℕ := ds.foldr Nat.lcm 1
def size (ds : List ℕ) : ℕ := (ds.map (fun d => (residues d).length)).sum

theorem common_dvd (ds : List ℕ) (m : ℕ) : common ds ∣ m ↔ ∀ d ∈ ds, d ∣ m := by
  induction ds with
  | nil => simp [common]
  | cons d ds ih =>
    change Nat.lcm d (common ds) ∣ m ↔ _
    rw [Nat.lcm_dvd_iff,ih]
    simp

theorem pieces_size (N : ℕ) (ds : List ℕ) : (pieces N ds).card = size ds := by
  induction ds with
  | nil => simp [pieces,size]
  | cons d ds ih =>
    simp only [pieces,Multiset.coe_card,List.flatMap_cons,List.length_append,
      block_size,size,List.map_cons,List.sum_cons,residues_size] at *
    rw [ih]

theorem count_angle (pn : 0 < N) (r : Axis → ℕ) (lt : ∀ i, r i < N) {j : ℕ} (hj : j < N) :
    (angles r).count j =
      multiplicity (fun i => Fractional.root N ^ r i) (Fractional.root N ^ j) := by
  have eq (i) : Fractional.root N ^ r i = Fractional.root N ^ j ↔ r i = j :=
    ⟨(primitive pn).pow_inj (lt i) hj,fun h => by rw [h]⟩
  rw [angles,Multiset.count_map,← Finset.filter_val,multiplicity,← Finset.card_def]
  congr 1
  ext i
  simp only [Finset.mem_filter,eq,eq_comm (a := j)]

theorem uniform_angles (pn : 0 < N) (r : Axis → ℕ) (h : ∀ i, 0 < r i ∧ r i < N)
    (rat : integralTraces (fun i => Fractional.root N ^ r i)) : uniform N (angles r) := by
  have per (j : ℕ) : (Fractional.root N ^ j)^N = 1 := orderOf_dvd_iff_pow_eq_one.mp (period_dvd pn j)
  constructor
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hj
    exact h i
  intro j k hj hk eq
  rw [count_angle pn r (fun i => (h i).2) hj,count_angle pn r (fun i => (h i).2) hk]
  exact equal_orders pn _ (fun i => per (r i)) rat (per j) eq

theorem integral_injective : Function.Injective integralCurrent := by
  intro a b eq
  obtain ⟨d,h⟩ := current_coordinates
  have t := congrArg d.equivFun eq
  rw [h,h] at t
  apply Lifts.separates
  intro x
  rw [← sum_chargeCoord leech leech_posDef,← sum_chargeCoord leech leech_posDef,t]

variable {g : Aut leechVOA}

theorem detects_period (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, (F.b i).val ∈ g.twistedEigenspace N (r i)) (free : Lifts.Free g)
    (m : ℕ) (h : ∀ i, periodAt N (r i) ∣ m) : orderOf g ∣ m := by
  have e : currentMap (g^m) = 1 := by
    apply F.b.ext
    intro i
    have t := ph i
    rw [← phase_eq,mem] at t
    have v := pow_eigen (g := g) (x := F.b i) (a := Fractional.root N ^ r i) (Subtype.ext t) m
    rw [show (Fractional.root N ^ r i)^m = 1 from orderOf_dvd_iff_pow_eq_one.mp (h i),one_smul] at v
    exact v
  rw [Lifts.exact_order free,orderOf_dvd_iff_pow_eq_one,← map_pow]
  apply LinearEquiv.ext
  intro a
  apply integral_injective
  exact (show currentMap (g^m) (integralCurrent a) = integralCurrent (Lifts.image (g^m) a)
    from Subtype.ext (Lifts.on_current _ _)).symm.trans (LinearMap.congr_fun e _)

theorem whole_spectrum (pn : 0 < N) (ord : orderOf g = N) (free : Lifts.Free g)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i)) :
    ∃ ds, angles r = pieces N ds ∧ ds.Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, 1 < d ∧ d ∣ N) ∧ size ds = 24 ∧ common ds = N := by
  have u := uniform_angles pn r (fun i => ⟨(ph i).1,(ph i).2.1⟩)
    (integral_angles F r (fun i => (ph i).2.2))
  obtain ⟨ds,e,p,h⟩ := decompose_blocks pn _ u 0 (fun _ _ => Nat.zero_le _)
  refine ⟨ds,e,p,fun d hd => (h d hd).2,?_,Nat.dvd_antisymm
    ((common_dvd _ _).mpr fun d hd => (h d hd).2.2) ?_⟩
  · rw [← pieces_size N,← e]; simp [angles,Axis]
  rw [← ord]
  apply detects_period F r (fun i => (ph i).2.2) free
  intro i
  have mem : r i ∈ angles r := Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  rw [e] at mem
  obtain ⟨d,hd,t⟩ := List.mem_flatMap.mp (show r i ∈ ds.flatMap (block N) from mem)
  rw [((mem_block pn (h d hd).2.2 _).mp t).2]
  exact (common_dvd ds _).mp dvd_rfl _ hd

#print axioms whole_spectrum
#check whole_spectrum
end MonsterRoute.Canonical.Quartic
