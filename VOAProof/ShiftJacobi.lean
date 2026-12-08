import FractionalJacobi
import ShiftEigenspaces
import SectorGluing

/-! Twisted Jacobi for all twenty-nine nonidentity powers of the
principal shift. This closes the sector construction. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3


private theorem finite_left (j : ℕ) (u v x : FockSpace) (l k m : ℤ) :
    (Function.support (Lterm j u v x l k m)).Finite := by
  obtain ⟨a,ha⟩ := truncation j u x
  obtain ⟨b,hb⟩ := truncation j v x
  apply Set.Finite.subset (Set.finite_Icc (0:ℤ) (max (a-k) (b-m)))
  intro d h
  rw [Function.mem_support] at h
  rw [Set.mem_Icc]
  refine ⟨not_lt.mp fun neg => h ?_,not_lt.mp fun hi => h ?_⟩
  · rw [Lterm,cbz_apply_neg _ neg,mul_zero,zero_smul]
  · by_cases neg : d < 0
    · rw [Lterm,cbz_apply_neg _ neg,mul_zero,zero_smul]
    rw [Lterm,ha _ (by omega),hb _ (by omega),map_zero,map_zero,smul_zero,sub_self,smul_zero]

private theorem finite_right (j : ℕ) (u v x : FockSpace) (l k m : ℤ) :
    (Function.support (Rterm j u v x l k m)).Finite := by
  obtain ⟨b,hb⟩ := (V).toPreVertexAlgebra.smul_eventually_zero u v
  apply Set.Finite.subset (Finset.range (b-l).toNat).finite_toSet
  intro d h
  apply Finset.mem_range.mpr
  by_contra bad
  apply h
  rw [Rterm,hb _ (by omega),map_zero,Pi.zero_apply,LinearMap.zero_apply,smul_zero]

variable {j : ℕ} {u v w x : FockSpace} {l k m : ℤ}

theorem Equation.add_left (h : Equation j u v x l k m) (g : Equation j w v x l k m) :
    Equation j (u+w) v x l k m := by
  have a (d) : Lterm j (u+w) v x l k m d = Lterm j u v x l k m d + Lterm j w v x l k m d := by
    simp only [Lterm,map_add,Pi.add_apply,LinearMap.add_apply,smul_add,smul_sub]
    abel
  have b (d) : Rterm j (u+w) v x l k m d = Rterm j u v x l k m d + Rterm j w v x l k m d := by
    simp only [Rterm,PreVertexAlgebra.smul_add_left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]
  unfold Equation at *
  simp_rw [a,b]
  rw [finsum_add_distrib (finite_left ..) (finite_left ..),
    finsum_add_distrib (finite_right ..) (finite_right ..),h,g]

theorem Equation.add_right (h : Equation j u v x l k m) (g : Equation j u w x l k m) :
    Equation j u (v+w) x l k m := by
  have a (d) : Lterm j u (v+w) x l k m d = Lterm j u v x l k m d + Lterm j u w x l k m d := by
    simp only [Lterm,map_add,Pi.add_apply,LinearMap.add_apply,smul_add,smul_sub]
    abel
  have b (d) : Rterm j u (v+w) x l k m d = Rterm j u v x l k m d + Rterm j u w x l k m d := by
    simp only [Rterm,PreVertexAlgebra.smul_add_right,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]
  unfold Equation at *
  simp_rw [a,b]
  rw [finsum_add_distrib (finite_left ..) (finite_left ..),
    finsum_add_distrib (finite_right ..) (finite_right ..),h,g]

private theorem one_block {p : Index} (hu : u ∈ bigradα triple p) (good : 30 ∣ k + offset j p) :
    Equation j u v x l k m := by
  have hv : v ∈ ⨆ q, bigradα triple q := by rw [bigradα_iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem q y hy => exact homogeneous j hu hy x l k m good
  | zero => simp [Equation,Lterm,Rterm,PreVertexAlgebra.smul_zero_right]
  | add _ _ _ _ h g => exact h.add_right g

theorem jacobi {i : ℕ} (le : i ≤ 30) :
    TwistedJacobi (principalShift ^ i) 30 (fields (30-i)) := by
  intro r u hu v x l k m hk
  norm_num only [Nat.cast_ofNat] at hk ⊢
  change Equation (30-i) u v x l k m
  have h := eligible le r k hk hu
  clear hu
  induction h using Submodule.iSup_induction' with
  | mem p a ha =>
    induction ha using Submodule.iSup_induction' with
    | mem good b hb => exact one_block hb good
    | zero => simp [Equation,Lterm,Rterm,PreVertexAlgebra.smul_zero_left]
    | add _ _ _ _ h g => exact h.add_left g
  | zero => simp [Equation,Lterm,Rterm,PreVertexAlgebra.smul_zero_left]
  | add _ _ _ _ h g => exact h.add_left g

theorem shift_sectors : ShiftSectors :=
  sectors_of_jacobi (fun _ _ lt => jacobi lt.le)

#print axioms jacobi
#check jacobi
#print axioms shift_sectors
#check shift_sectors
end MonsterRoute.Neighbour.Li
