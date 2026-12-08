import NativePascal
import NativeSkew

/-! For each pair and each input vector it suffices to check one
outer numerator in one ordered product. Pascal propagation gives
the other large numerators. The vacuum case forces translation. -/
noncomputable section
namespace MonsterRoute.Fractional.Native
open MonsterRoute.Fractional.Column (Trunc)
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ)
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {Y : A →ₗ[ℂ] ℤ → End ℂ M} {Z : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N}

structure Assoc (g : Aut V) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (Z : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N) : Prop where
  vac : ∀ k x, Y V.vacuum k x = if k = -(n:ℤ) then x else 0
  cut : Trunc Y
  support : ∀ j u, u ∈ g.twistedEigenspace n j → ∀ k : ℤ, (k+j)%n ≠ 0 → Y u k = 0
  outer : ∀ j u, u ∈ g.twistedEigenspace n j → ∀ k : ℤ, (k+j)%n ≠ 0 → Z u k = 0
  one : ∀ j u, u ∈ g.twistedEigenspace n j → ∀ v x, ∃ K : ℤ, (K+j)%n = 0 ∧
    ∀ l m, forward n Y Z u v x l K m = iterate n V Z u v x l K m

variable {n} [NeZero n] (H : Assoc n g Y Z)

include H in
theorem large {j u} (hu : u ∈ g.twistedEigenspace n j) (v x) :
    ∃ K : ℤ, ∀ k ≥ K, (k+j)%n = 0 → ∀ l m, forward n Y Z u v x l k m = iterate n V Z u v x l k m := by
  obtain ⟨K,hk,e⟩ := H.one j u hu v x
  have all : ∀ d : ℕ, ∀ l m, forward n Y Z u v x l (K+n*d) m = iterate n V Z u v x l (K+n*d) m := by
    intro d
    induction d with
    | zero => simpa using e
    | succ d ih =>
      intro l m
      have t := ih (l+1) m
      rw [forward_step Y Z H.cut,iterate_step,ih] at t
      rw [show K+n*(d.succ:ℤ) = K+n*d+n by push_cast; ring]
      exact (sub_left_inj.mp t)
  refine ⟨K,fun k le good => ?_⟩
  have dvd := dvd_sub (Int.dvd_of_emod_eq_zero good) (Int.dvd_of_emod_eq_zero hk)
  rw [add_sub_add_right_eq_sub] at dvd
  obtain ⟨d,hd⟩ := dvd
  have pos : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
  have md : 0 ≤ (n:ℤ)*d := by rw [← hd]; omega
  have nd : 0 ≤ d := nonneg_of_mul_nonneg_right md pos
  rw [show k = K+n*(d.toNat:ℤ) by rw [Int.toNat_of_nonneg nd]; omega]
  exact all _

open Column.Boundary (minus_two)

include H in
theorem derivative_on {j u} (hu : u ∈ g.twistedEigenspace n j) (q : ℤ) (x : M) :
    Z (V.T u) q x = (-(q:ℂ)/n) • Z u (q-n) x := by
  by_cases p : (q+j)%n = 0
  · obtain ⟨K,e⟩ := large H hu V.vacuum x
    let d := (K-q).toNat
    let k := q+n*((d:ℤ)+1)
    let m := q-k
    have pn : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    have ge : (d:ℤ)+1 ≤ n*((d:ℤ)+1) := le_mul_of_one_le_left (by omega) (by omega)
    have t := e k (by unfold k; unfold d at *; omega)
      (by unfold k; rw [add_right_comm,Int.add_mul_emod_self_left,p]) (-2) m
    unfold forward iterate at t
    rw [finsum_eq_single _ (d:ℤ),Twist.first_two] at t
    · rw [ordered,minus_two,H.vac,ite_eq_left (by unfold m k; ring),
        show -2*n+k-(d:ℤ)*n = q-n by unfold k;ring] at t
      simp only [right,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,sub_zero,
        show k+m = q by unfold m;ring,add_zero, Twist.create,
        show (-2:ℤ)+1 = -1 by decide] at t
      norm_num [cbinom] at t
      have ratio : (k:ℂ)/n = (q:ℂ)/n+(d+1) := by
        unfold k
        push_cast
        rw [add_div,mul_div_cancel_left₀ _ nn]
      rw [Twist.create,ratio] at t
      rw [neg_div]
      linear_combination (norm := module) -t
    · intro i hi
      rw [right,V.smul_vacuum_nonneg _ (by omega)]
      simp
    · intro i hi
      rw [ordered,H.vac,ite_eq_right (by
        intro eq
        apply hi
        apply mul_right_cancel₀ pn.ne'
        unfold m k at eq
        linear_combination eq),map_zero,smul_zero]
  · have h : V.T u ∈ g.twistedEigenspace n j := by
      rw [Aut.twistedEigenspace,End.mem_eigenspace_iff] at hu ⊢
      change g u = _ at hu
      change g (V.T u) = _
      rw [← Twist.create,g.map_smul',g.map_vacuum,hu,V.smul_smul_left,Twist.create]
    rw [H.outer _ _ h _ p,H.outer _ _ hu _ (by rw [sub_add_eq_add_sub,Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]; exact p)]
    simp

include H in
theorem derivative (per : g^n = 1) : Deriv n V Z := by
  intro u k x
  let S : Submodule ℂ A :=
    { carrier := {v | Z (V.T v) k x = (-(k:ℂ)/n) • Z v (k-n) x}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        simp only [Set.mem_ofPred_eq,map_add,Pi.add_apply,LinearMap.add_apply,smul_add] at *
        rw [hv,hw]
      smul_mem' := by
        intro c v hv
        simp only [Set.mem_ofPred_eq,map_smul,Pi.smul_apply,LinearMap.smul_apply] at *
        rw [hv,smul_comm] }
  have top := Fractional.split (NeZero.pos n) per S (fun _ _ h => derivative_on H h k x)
  exact (show u ∈ S by rw [top];trivial)

#print axioms derivative
end MonsterRoute.Fractional.Native
