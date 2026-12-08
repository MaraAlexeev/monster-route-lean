import HalfPascal
import HalfSkew

/-! For each pair and each input vector it suffices to check one
outer numerator in one ordered product. Pascal propagation gives
the other large numerators. The vacuum case forces translation. -/
noncomputable section
namespace MonsterRoute.Fractional.Column.Boundary
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {Y : A →ₗ[ℂ] ℤ → End ℂ M}

structure Assoc (g : Aut V) (Y : A →ₗ[ℂ] ℤ → End ℂ M) : Prop where
  vac : ∀ k x, Y V.vacuum k x = if k = -2 then x else 0
  cut : Trunc Y
  support : ∀ j u, u ∈ g.twistedEigenspace 2 j → ∀ k : ℤ, (k+j)%2 ≠ 0 → Y u k = 0
  one : ∀ j u, u ∈ g.twistedEigenspace 2 j → ∀ v x, ∃ K : ℤ, (K+j)%2 = 0 ∧
    ∀ l m, forward Y u v x l K m = iterate V Y u v x l K m

variable (H : Assoc g Y)

include H in
theorem large {j u} (hu : u ∈ g.twistedEigenspace 2 j) (v x) :
    ∃ K : ℤ, ∀ k ≥ K, (k+j)%2 = 0 → ∀ l m, forward Y u v x l k m = iterate V Y u v x l k m := by
  obtain ⟨K,hk,e⟩ := H.one j u hu v x
  have all : ∀ d : ℕ, ∀ l m, forward Y u v x l (K+2*d) m = iterate V Y u v x l (K+2*d) m := by
    intro d
    induction d with
    | zero => simpa using e
    | succ d ih =>
      intro l m
      have t := ih (l+1) m
      rw [forward_step Y H.cut,iterate_step,ih] at t
      rw [show K+2*(d.succ:ℤ) = K+2*d+2 by omega]
      exact (sub_left_inj.mp t)
  exact ⟨K,fun k _ _ => by rw [show k = K+2*(((k-K)/2).toNat:ℤ) by omega];exact all _⟩

theorem minus_two (d : ℕ) : negOnePow (d:ℤ) * cbz (-2) d = (d:ℂ)+1 := by
  induction d with
  | zero => simp [negOnePow]
  | succ d ih =>
    have e := cbz_pascal_up (-2) ((d:ℤ)+1)
    rw [show (-2:ℤ)+1 = -1 by decide, add_sub_cancel_right] at e
    have t : negOnePow ((d:ℤ)+1) * cbz (-1) ((d:ℤ)+1) = 1 := by
      rw [show (d:ℤ)+1 = ((d+1:ℕ):ℤ) by omega,negOnePow_natCast,ZhuRes.cbz_neg_one,← mul_pow]
      simp
    rw [e,negOnePow_succ] at t
    rw [Nat.cast_succ,Nat.cast_succ,negOnePow_succ]
    linear_combination t + ih

include H in
theorem derivative_on {j u} (hu : u ∈ g.twistedEigenspace 2 j) (q : ℤ) (x : M) :
    Y (V.T u) q x = (-(q:ℂ)/2) • Y u (q-2) x := by
  by_cases p : (q+j)%2 = 0
  · obtain ⟨K,e⟩ := large H hu V.vacuum x
    let d := (K-q).toNat
    let k := q+2*((d:ℤ)+1)
    let m := q-k
    have t := e k (by unfold k d;omega) (by unfold k;omega) (-2) m
    unfold forward iterate at t
    rw [finsum_eq_single _ (d:ℤ),Twist.first_two] at t
    · rw [ordered,minus_two,H.vac,ite_eq_left (by unfold m k;omega),
        show -2*2+k-(d:ℤ)*2 = q-2 by unfold k;ring] at t
      simp only [right,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,sub_zero,
        show k+m = q by unfold m;ring,add_zero, Twist.create,
        show (-2:ℤ)+1 = -1 by decide] at t
      norm_num [cbinom] at t
      unfold k at t
      push_cast at t
      rw [Twist.create] at t
      linear_combination (norm := module) -t
    · intro i hi
      rw [right,V.smul_vacuum_nonneg _ (by omega)]
      simp
    · intro i hi
      rw [ordered,H.vac,ite_eq_right (by unfold m k;omega),map_zero,smul_zero]
  · have h : V.T u ∈ g.twistedEigenspace 2 j := by
      rw [Aut.twistedEigenspace,End.mem_eigenspace_iff] at hu ⊢
      change g u = _ at hu
      change g (V.T u) = _
      rw [← Twist.create,g.map_smul',g.map_vacuum,hu,V.smul_smul_left,Twist.create]
    rw [H.support _ _ h _ p,H.support _ _ hu _ (by omega)]
    simp

include H in
theorem derivative (per : g^2 = 1) : Deriv V Y := by
  intro u k x
  let S : Submodule ℂ A :=
    { carrier := {v | Y (V.T v) k x = (-(k:ℂ)/2) • Y v (k-2) x}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        simp only [Set.mem_ofPred_eq,map_add,Pi.add_apply,LinearMap.add_apply,smul_add] at *
        rw [hv,hw]
      smul_mem' := by
        intro c v hv
        simp only [Set.mem_ofPred_eq,map_smul,Pi.smul_apply,LinearMap.smul_apply] at *
        rw [hv,smul_comm] }
  have top := Fractional.split (by decide) per S (fun _ _ h => derivative_on H h k x)
  exact (show u ∈ S by rw [top];trivial)

#print axioms derivative
end MonsterRoute.Fractional.Column.Boundary
