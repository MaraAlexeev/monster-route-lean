import VOA.Moonshine.MoonshineCNGammaZeroCosets
import Mathlib.RingTheory.Int.Basic
import CommonGrid
import MoonCusp
import VOA.Moonshine.MoonshineLRConwayNortonFinal

/-! A single lower translation reduces the congruence level.
We need no relation between the old and new levels. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

theorem choose_top (pm : 0 < M) {a c : ℤ} (ac : IsCoprime a c) :
    ∃ t : ℤ, IsCoprime (a+t*c) (M:ℤ) := by
  let P := M.primeFactors.filter (fun p : ℕ => ¬ (p:ℤ) ∣ a)
  let t := ∏ p ∈ P, p
  refine ⟨t,Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_of_dvd ?_)⟩
  intro p hp ha hm
  rw [Int.natAbs_natCast] at hm
  have mem := (Nat.mem_primeFactors.mpr ⟨hp,hm,pm.ne'⟩)
  have h := Int.natCast_dvd.mpr ha
  by_cases pa : (p:ℤ) ∣ a
  · have pt : ¬ (p:ℤ) ∣ t := by
      intro d
      obtain ⟨q,hq,dq⟩ := ((hp.prime.dvd_finsetProd_iff (S := P) id).mp (Int.natCast_dvd_natCast.mp d))
      obtain ⟨pq,na⟩ := mem_filter.mp hq
      have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp pq).1).mp dq
      exact na (eq ▸ pa)
    have pc := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
      (show (p:ℤ) ∣ (t:ℤ)*c by simpa using dvd_sub h pa)
    have d := pc.resolve_left pt
    obtain ⟨u,v,e⟩ := ac
    have one : (p:ℤ) ∣ 1 := e ▸ dvd_add (dvd_mul_of_dvd_right pa u) (dvd_mul_of_dvd_right d v)
    exact hp.not_dvd_one (by exact_mod_cast one)
  · have pt : p ∣ t := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨mem,pa⟩)
    have d : (p:ℤ) ∣ (t:ℤ)*c := dvd_mul_of_dvd_left (by exact_mod_cast pt) c
    exact pa (by simpa using dvd_sub h d)

def lower (k : ℤ) := slOfDetOne 1 0 k 1 (by ring)

theorem lower_add (k j : ℤ) : lower (k+j) = lower k * lower j := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [lower,Matrix.mul_apply,Fin.sum_univ_two]

theorem lower_mem (H : Subgroup (SL(2,ℤ))) (k : ℤ) (h : lower k ∈ H) (t : ℤ) :
    lower (k*t) ∈ H := by
  induction t using Int.induction_on with
  | zero =>
    rw [mul_zero,show lower 0 = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lower]]
    exact H.one_mem
  | succ i ih =>
    rw [mul_add,mul_one,lower_add]
    exact H.mul_mem ih h
  | pred i ih =>
    apply (H.mul_mem_cancel_right h).mp
    rw [← lower_add,mul_sub,mul_one,sub_add_cancel]
    exact ih

theorem reduce_level (pm : 0 < M) (H : Subgroup (SL(2,ℤ))) (old : Gamma0 M ≤ H)
    (step : lower N ∈ H) : Gamma0 N ≤ H := by
  intro γ hγ
  have ac : IsCoprime (γ 0 0) (γ 1 0) :=
    ⟨γ 1 1,-γ 0 1,by rw [mul_comm (γ 1 1),neg_mul,← sub_eq_add_neg,← Matrix.det_fin_two]; exact γ.property⟩
  obtain ⟨t,u,v,e⟩ := choose_top pm ac
  have c : (N:ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨d,cd⟩ := c
  have top : upperSL t ∈ H := old (by rw [Gamma0_mem]; simp [upperSL])
  have low := lower_mem H N step (-d*u)
  apply (H.mul_mem_cancel_left top).mp
  apply (H.mul_mem_cancel_left low).mp
  apply old
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨(N:ℤ)*d*v,?_⟩
  change ((lower ((N:ℤ)*(-d*u))).val * ((upperSL t).val * γ.val)) 1 0 = _
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  change ((N:ℤ)*(-d*u))*(1*γ 0 0+t*γ 1 0)+1*(0*γ 0 0+1*γ 1 0) = _
  rw [cd] at e ⊢
  linear_combination -(N:ℤ)*d*e

#print axioms reduce_level
end MonsterRoute.Modular
end

/-! In the only problematic case the original symmetry order
itself is a congruence level. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical Heat Heat.Twining Fractional

def fixes (F : ℍ → ℂ) : Subgroup (SL(2,ℤ)) where
  carrier := {γ | ∀ τ, F (γ • τ) = F τ}
  one_mem' := fun τ => by rw [one_smul]
  mul_mem' := fun {γ δ} h t τ => by rw [mul_smul,h,t]
  inv_mem' := fun {γ} h τ => (h (γ⁻¹ • τ)).symm.trans (by rw [smul_inv_smul])

theorem lower_of_period {F : ℍ → ℂ}
    (p : ∀ τ σ : ℍ, (σ:ℂ) = (τ:ℂ)+N → F (ModularGroup.S • σ) = F (ModularGroup.S • τ)) :
    lower N ∈ fixes F := by
  intro τ
  let σ := (upperSL N)⁻¹ • ModularGroup.S⁻¹ • τ
  have t : ((upperSL N • σ : ℍ):ℂ) = (σ:ℂ)+N := by
    rw [specialLinearGroup_apply]
    simp [upperSL,slOfDetOne]
  have eq : lower N * ModularGroup.S * upperSL N = ModularGroup.S := by
    ext i j
    change ((lower N).val * ModularGroup.S.val * (upperSL N).val) i j = _
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [lower,upperSL,slOfDetOne,ModularGroup.S]
  have e : ModularGroup.S • upperSL N • σ = τ := by simp [σ]
  have a : lower N • τ = ModularGroup.S • σ := by
    calc
      _ = lower N • ModularGroup.S • upperSL N • σ := congrArg _ e.symm
      _ = _ := by rw [← mul_smul,← mul_smul,eq]
  rw [a,← p σ _ t,e]

theorem zero_level (g : Aut VnatVOA) (pn : 0 < orderOf g) (move : has_move g)
    (bad : ¬ nonvanishing_cusp g) : Gamma0 (orderOf g) ≤ fixes (mckayThompsonFun g) := by
  obtain ⟨Γ,M,⟨pm,_,inc,_⟩,H⟩ := M8.conwayNortonConjecture_holds g
  apply reduce_level pm
  · intro γ h τ
    exact H.invariant (mapGL ℝ γ) (inc ⟨γ,h,rfl⟩) τ
  apply lower_of_period
  have one : gamma1GL M ≤ Γ := by
    rintro _ ⟨γ,h,rfl⟩
    apply inc
    refine ⟨γ,?_,rfl⟩
    change γ ∈ Gamma1 M at h
    rw [Gamma1_mem] at h
    change γ ∈ Gamma0 M
    rw [Gamma0_mem]
    tauto
  let δ := mapGL ℝ ModularGroup.S
  have dp : 0 < δ.det.val := by rw [show δ.det.val = 1 from det_val_mapGL _]; exact one_pos
  have per := periodic_comp_smul_ofComplex (f := mckayThompsonFun g) (δ := δ) (h := M)
    (H.invariant _ (conj_glUpperUnipotent_mem_of_gamma1GL_le one ModularGroup.S))
  have smooth := H.holomorphic.comp (mdifferentiable_smul dp)
  have lim : Tendsto (fun τ : ℍ => mckayThompsonFun g (ModularGroup.S • τ)) atImInfty (𝓝 0) :=
    not_not.mp bad
  obtain ⟨Y,hy,e,cy⟩ := move
  obtain ⟨s,_⟩ := first_sample (Y := Y) cy
  obtain ⟨m,_,grid⟩ := realized_grid pn ⟨Y,hy,e,cy⟩ s
  intro τ σ step
  rw [← inserted_function g pn]
  apply finite_period s pn pm (pow_orderOf_eq_one g) moon_good.2.1 moon_good.2.2 moon_charge grid
    (d := insertMoon g pn) rfl _ _ _ τ σ step
  · unfold at_zero; rw [inserted_function]; exact per
  · unfold at_zero; rw [inserted_function]; exact smooth
  · unfold at_zero; rw [inserted_function]; exact lim.isBigO_one ℝ

#print axioms zero_level
end MonsterRoute.Modular
end
