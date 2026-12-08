import VOA.Foundations.CartanLattices
import VOA.Foundations.LatticeCocycle

/-! Orthogonal powers of LeanVOA's E8. The carrier is a finite product of
copies of the actual Cartan lattice. This also covers the empty power. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.IntegralLattice VOA.CartanLattices

def copies (L : IntegralLattice.{0}) (m : ℕ) : IntegralLattice where
  carrier := Fin m → L.carrier
  form :=
    { toFun := fun x =>
        { toFun := fun y => ∑ i, L.form (x i) (y i)
          map_add' := by intros; simp [Finset.sum_add_distrib]
          map_smul' := by intros; simp [Finset.mul_sum] }
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  isSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro x y
    change (∑ i, L.form (x i) (y i)) = ∑ i, L.form (y i) (x i)
    exact Finset.sum_congr rfl (fun i _ => L.isSymm.eq (x i) (y i))

theorem copies_even {L : IntegralLattice.{0}} (h : L.Even) (m : ℕ) :
    (copies L m).Even := by
  intro v
  change 2 ∣ ∑ i, L.form (v i) (v i)
  exact Finset.dvd_sum fun i _ => h (v i)

theorem copies_pos {L : IntegralLattice.{0}} (h : L.PosDef) (m : ℕ) :
    (copies L m).PosDef := by
  intro v hv
  change (Fin m → L.carrier) at v
  change v ≠ 0 at hv
  change 0 < ∑ i, L.form (v i) (v i)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,h _ hj⟩
  by_cases z : v i = 0
  · simp [z]
  · exact (h _ z).le

theorem copies_rank (L : IntegralLattice.{0}) (m : ℕ) :
    rank (copies L m) = m * rank L := by
  change Module.finrank ℤ (Fin m → L.carrier) = m * Module.finrank ℤ L.carrier
  simp [Module.finrank_pi_fintype]

theorem e8_power_rank (m : ℕ) : rank (copies e8 m) = 8*m := by
  rw [copies_rank, mul_comm]
  congr 1
  change Module.finrank ℤ (Fin 8 → ℤ) = 8
  simp

#print axioms copies_even
#print axioms copies_pos
#print axioms e8_power_rank
end MonsterRoute
