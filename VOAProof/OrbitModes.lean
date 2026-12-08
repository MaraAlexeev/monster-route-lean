import RowSum
import ProductPaths

/-! Assemble the shifted maps on a finite sum of ordinary
modules. The cut on rational modes is uniform over the residue
classes. The acting algebra is given by its old summands. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA Module
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {G : Type} [AddCommGroup G] [Fintype G]

private theorem uniform {I : Type} [Finite I] (P : I → ℤ → Prop)
    (h : ∀ i, ∃ k, ∀ n, k ≤ n → P i n) : ∃ k, ∀ i n, k ≤ n → P i n := by
  choose k e using h
  obtain ⟨b,t⟩ := (Set.finite_range k).bddAbove
  exact ⟨b,fun i n hn => e i n ((t ⟨i,rfl⟩).trans hn)⟩

theorem Arrow.cut {A B P : LWModule W} (Y : Arrow A B P) (u : A.carrier) (v : B.carrier)
    {N : ℕ} (pos : 0 < N) : ∃ b : ℤ, ∀ k : ℤ, b ≤ k → Y.val ((k:ℂ)/N) u v = 0 := by
  have p : (0:ℤ) < N := by exact_mod_cast pos
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  obtain ⟨b,t⟩ := uniform (fun i : Fin N => fun k : ℤ =>
    Y.val ((i.val:ℂ)/N + k) u v = 0) (fun i => Y.property.truncation u v _)
  refine ⟨(b+1)*N,fun k l => ?_⟩
  let i : Fin N := ⟨(k % (N:ℤ)).toNat,by
    have := Int.emod_lt_of_pos k p
    omega⟩
  have e : (i.val:ℤ) = k % (N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')
  have d : (i.val:ℤ)+(N:ℤ)*(k/N) = k := by rw [e,Int.emod_add_mul_ediv]
  have m : b ≤ k/(N:ℤ) := (Int.le_ediv_iff_mul_le p).mpr (by nlinarith)
  rw [show (k:ℂ)/N = (i.val:ℂ)/N + ((k/(N:ℤ):ℤ):ℂ) by
    have z := congrArg (fun j : ℤ => (j:ℂ)) d
    push_cast at z
    field_simp
    linear_combination -z]
  exact t i _ m

structure Split (A : G → LWModule W) (V : Type) [AddCommGroup V] [Module ℂ V] where
  put : ∀ i, (A i).carrier →ₗ[ℂ] V
  get : ∀ i, V →ₗ[ℂ] (A i).carrier
  same : ∀ i x, get i (put i x) = x
  off : ∀ i j, i ≠ j → ∀ x, get i (put j x) = 0
  total : ∀ x, ∑ i, put i (get i x) = x

namespace Split
variable {A M : G → LWModule W} (B : Split A V)
    (Y : ∀ i j k, i+j=k → Arrow (A i) (M j) (M k)) (N : ℕ)

def modes : V →ₗ[ℂ] ℤ → End ℂ (RowSum.Space M) where
  toFun u k :=
    ∑ i, ∑ j, (RowSum.put M (i+j)).comp
      (((Y i j (i+j) rfl).val ((k:ℂ)/N) (B.get i u)).comp (RowSum.get M j))
  map_add' := by
    intro u v
    funext k
    simp only [map_add,LinearMap.add_comp,LinearMap.comp_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' := by
    intro c u
    funext k
    simp only [map_smul,LinearMap.smul_comp,LinearMap.comp_smul,Finset.smul_sum,Pi.smul_apply,
      RingHom.id_apply]

theorem apply_modes (u : V) (k : ℤ) (x : RowSum.Space M) :
    B.modes Y N u k x =
      ∑ i, ∑ j, RowSum.put M (i+j) ((Y i j (i+j) rfl).val ((k:ℂ)/N) (B.get i u) (x j)) := by
  simp only [modes,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.comp_apply,RowSum.get,
    LinearMap.proj_apply]

theorem single (i j d : G) (p : i+j=d) (u : (A i).carrier) (x : (M j).carrier) (k : ℤ) :
    B.modes Y N (B.put i u) k (RowSum.put M j x) =
      RowSum.put M d ((Y i j d p).val ((k:ℂ)/N) u x) := by
  subst d
  rw [apply_modes,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j,B.same,RowSum.same]
    · intro t _ ne
      rw [RowSum.off M ne,map_zero,map_zero]
    · simp
  · intro t _ ne
    exact Finset.sum_eq_zero (fun _ _ => by rw [B.off t i ne,map_zero,LinearMap.zero_apply,map_zero])
  · simp

theorem truncated (pos : 0 < N) : Truncated (B.modes Y N) := by
  intro u x
  obtain ⟨b,t⟩ := uniform (fun i : G => fun k => ∀ j,
    (Y i j (i+j) rfl).val ((k:ℂ)/N) (B.get i u) (x j) = 0) (fun i => by
      obtain ⟨b,t⟩ := uniform (fun j : G => fun k => (Y i j (i+j) rfl).val
        ((k:ℂ)/N) (B.get i u) (x j) = 0) (fun j => Arrow.cut _ _ _ pos)
      exact ⟨b,fun k h j => t j k h⟩)
  refine ⟨b,fun k h => ?_⟩
  rw [apply_modes]
  exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by rw [t i k h j,map_zero]))

#print axioms single
#print axioms truncated
end Split
end MonsterRoute.Channels
