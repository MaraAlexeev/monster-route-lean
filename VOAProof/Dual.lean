import ShiftLattice

/-! Integral duality for the shifted lattice. The dual basis of E8 is
integral. Test against the index-30 kernel and one glued vector to show
that every integral functional on the neighbour is represented in it. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA Alcove

def weights : Fin 8 → E :=
  ![![4,5,7,10,8,6,4,2], ![5,8,10,15,12,9,6,3],
    ![7,10,14,20,16,12,8,4], ![10,15,20,30,24,18,12,6],
    ![8,12,16,24,20,15,10,5], ![6,9,12,18,15,12,8,4],
    ![4,6,8,12,10,8,6,3], ![2,3,4,6,5,4,3,2]]

theorem weights_pair (i j : Fin 8) : B (weights i) (simple j) = if i = j then 1 else 0 := by
  rw [evalB]
  fin_cases i <;> fin_cases j <;> decide

theorem readE (i : Fin 8) (x : E) : B (weights i) x = x i := by
  conv_lhs => rhs; rw [← basis_sum x]
  simp only [map_sum,map_smul,smul_eq_mul,weights_pair]
  simp

abbrev Idx := Fin 3 × Fin 8
def unitVec (a : Idx) : Fin 3 → E := fun i => if a.1 = i then simple a.2 else 0
def dualVec (a : Idx) : triple.carrier := fun i => if a.1 = i then weights a.2 else 0

theorem read (a : Idx) (x : triple.carrier) : F (dualVec a) x = x a.1 a.2 := by
  change (∑ i, B (if a.1 = i then weights a.2 else 0) (x i)) = _
  rw [Finset.sum_eq_single a.1]
  · rw [ite_eq_left rfl]; exact readE _ _
  · intro i _ ne; rw [ite_eq_right (Ne.symm ne),map_zero]; rfl
  · simp

theorem expandTriple (x : triple.carrier) : ∑ a : Idx, x a.1 a.2 • unitVec a = x := by
  funext i j
  simp [Fintype.sum_prod_type,Finset.sum_apply,unitVec,simple,ite_apply]
  rw [Finset.sum_eq_single j] <;> simp_all [eq_comm]

theorem represent (f : triple.carrier →ₗ[ℤ] ℤ) : ∃ z, ∀ y, F z y = f y := by
  refine ⟨∑ a : Idx, f (unitVec a) • dualVec a,fun y => ?_⟩
  conv_rhs => rw [← expandTriple y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,read]
  change (∑ a : Idx, f (unitVec a) * y a.1 a.2) = _
  have t (u : Idx → triple.carrier) :
      (∑ a : Idx, f (u a) * y a.1 a.2) = f (∑ a : Idx, y a.1 a.2 • u a) := by
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun a _ => mul_comm (f (u a)) (y a.1 a.2))
  exact t unitVec

theorem kernel_test (z : triple.carrier) (hz : ∀ v : N, 900 ∣ F z v)
    (y : triple.carrier) : 30 ∣ F z y - F diagonal y * F z testRoot := by
  let b := y - F diagonal y • testRoot
  have g : glue b 0 := by
    unfold glue b
    rw [map_sub,map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
    simp
  have h := hz ⟨num b 0,b,0,g,rfl⟩
  change 900 ∣ F z (num b 0) at h
  rw [num,zero_smul,add_zero,map_smul,smul_eq_mul] at h
  unfold b at h
  rw [map_sub,map_smul,smul_eq_mul] at h
  omega

theorem dual_mem (z : triple.carrier) (hz : ∀ v : N, 900 ∣ F z v) : z ∈ N := by
  let k := F z testRoot
  have coord (i : Fin 3) (j : Fin 8) : 30 ∣ z i j - k * diagonal i j := by
    have t := kernel_test z hz (dualVec (i,j))
    rw [fsym z,fsym diagonal,read,read,mul_comm] at t
    exact t
  choose x hx using coord
  have eq : num x k = z := by
    funext i j
    change 30 * x i j + k * diagonal i j = z i j
    linarith [hx i j]
  let b := (-31:ℤ) • testRoot
  have g : glue b 1 := by
    unfold glue b
    rw [map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
    decide
  have t := hz ⟨num b 1,b,1,g,rfl⟩
  change 900 ∣ F z (num b 1) at t
  rw [← eq] at t
  have db : F diagonal b = -31 := by
    unfold b
    rw [map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair,mul_one]
  have aux (u : triple.carrier) (m : ℤ) (d : 900 ∣ F (num u m) (num b 1)) : glue u m := by
    simp only [num,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      db,fsym u diagonal,show F diagonal diagonal = 1860 from diagonal_norm] at d
    unfold glue
    omega
  exact ⟨x,k,aux x k t,eq⟩

theorem perfect (f : N →ₗ[ℤ] ℤ) : ∃ w : N, ∀ v : N, pair w v = f v := by
  obtain ⟨z,h⟩ := represent (f.comp lift900)
  have t (v : N) : F z v = 900 * f v := by
    have eq : lift900 v = (900:ℤ) • v := Subtype.ext rfl
    rw [h,LinearMap.comp_apply,eq,map_smul,smul_eq_mul]
  let w : N := ⟨z,dual_mem z (fun v => ⟨f v,t v⟩)⟩
  refine ⟨w,fun v => ?_⟩
  have e : pair w v * 900 = 900 * f v := (scale w v).trans (t v)
  omega

#print axioms perfect
end MonsterRoute.Neighbour
