import LeechCofinite
import ConcreteLattice
import Membership
import Isometry

/-! The starting lattices and the Leech theory belong to the fixed graph.
The remaining module questions concern Moonshine alone. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.CartanLattices Neighbour Alcove

private theorem e8_pairing (f : E →ₗ[ℤ] ℤ) : ∃ y, ∀ x, B x y = f x := by
  refine ⟨∑ j, f (simple j) • weights j,fun x => ?_⟩
  rw [show ∀ u v : E, B u v = B v u from e8.isSymm.eq]
  conv_rhs => rw [← basis_sum x]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,readE]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem power_pairing (m : ℕ) (f : (Fin m → E) →ₗ[ℤ] ℤ) :
    ∃ y, ∀ x, (copies e8 m).form x y = f x := by
  let embed := fun j : Fin m => LinearMap.single ℤ (fun _ : Fin m => E) j
  choose y hy using fun j => e8_pairing (f.comp (embed j))
  refine ⟨y,fun x => ?_⟩
  change (Fin m → E) at x
  change (∑ i, B (x i) (y i)) = f x
  simp only [hy,LinearMap.comp_apply,← map_sum]
  congr 1
  ext i
  simp [embed,Finset.sum_apply,Pi.single_apply,ite_apply]

theorem initial_good (m : ℕ) : Good (pack (start m)) := by
  obtain ⟨r,h⟩ := unimodular_modules (copies e8 m) (copies_even e8_even m)
    (copies_pos e8_posDef m) (power_pairing m)
  exact ⟨(start_strongFinite m).vacuum_ne_zero,⟨start_strongFinite m,r⟩,h⟩

theorem leech_good : Good (pack leechVOA) := by
  have dual (f : leech.carrier →ₗ[ℤ] ℤ) : ∃ y, ∀ x, leech.form x y = f x := by
    obtain ⟨w,h⟩ := Neighbour.perfect (f.comp leechIsometry.toLinearMap)
    refine ⟨leechIsometry w,fun x => ?_⟩
    obtain ⟨z,rfl⟩ := leechIsometry.surjective x
    exact (leech.isSymm.eq _ _).trans ((isometry_form w z).trans (h z))
  obtain ⟨r,h⟩ := unimodular_modules leech leech_even leech_posDef dual
  exact ⟨leech_strongFinite.vacuum_ne_zero,⟨leech_strongFinite,r⟩,h⟩

theorem plus_cofinite : C2Cofinite leechVOAPlus :=
  leech_fixed_cofinite leech_good.2.1

theorem moon_cofinite : C2Cofinite VnatVOA :=
  moon_of_fixed plus_cofinite

structure ModuleInputs : Prop where
  moonRat : AdmissiblyRational VnatVOA
  moonHol : Holomorphic VnatVOA

theorem ModuleInputs.moon (h : ModuleInputs) : Good (pack VnatVOA) :=
  ⟨VnatVOA_vacuum_ne_zero,⟨⟨VnatVOA_isSimple,moon_selfDual,moon_cofinite⟩,h.moonRat⟩,h.moonHol⟩

theorem ModuleInputs.inversion (h : ModuleInputs) : Edge leechPoint 2 moonPoint :=
  inversion_edge leech_good h.moon

#print axioms initial_good
#print axioms leech_good
#print axioms plus_cofinite
#print axioms moon_cofinite
#print axioms ModuleInputs.inversion
end MonsterRoute.Canonical
