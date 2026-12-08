import HalfAssoc

/-! One ordered association test per pair implies full half-twisted
Jacobi. The proof works with arbitrary truncated fields on a vector
space, without grading, simplicity, or any locality hypothesis. -/
noncomputable section
namespace MonsterRoute.Fractional.Column.Boundary
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {Y : A →ₗ[ℂ] ℤ → End ℂ M}

theorem vanish_ordered (u v : A) (x : M) (l k m : ℤ)
    (cut : ∀ r ≥ m, Y v r x = 0) : forward Y u v x l k m = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  rcases lt_or_ge i 0 with neg|nn
  · simp [ordered,cbz_apply_neg _ neg]
  simp [ordered,cut _ (by omega : m ≤ m+i*2)]

theorem reverse_iterate (der : Deriv V Y) (u v : A) (x : M) (l k m : ℤ) :
    iterate V Y u v x l k m = -negOnePow l • iterate V Y v u x l m k := by
  obtain ⟨a,ha⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero v u
  let d := (max a b-l).toNat
  have c : ∀ i : ℕ, d ≤ i → V.smul u (l+i) v = 0 := fun i hi => ha _ (by unfold d at hi;omega)
  have t : ∀ i : ℕ, d ≤ i → V.smul v (l+i) u = 0 := fun i hi => hb _ (by unfold d at hi;omega)
  rw [isum V Y c,isum V Y t]
  exact reverse_sum V Y der u v x l k m _ (fun _ hi => t _ (by omega))

variable (H : Assoc g Y)
include H

theorem on_phase (per : g^2 = 1) {a b u v}
    (hu : u ∈ g.twistedEigenspace 2 a) (hv : v ∈ g.twistedEigenspace 2 b)
    (x : M) (l k m : ℤ) (hk : (k+a)%2 = 0) : identity V Y u v x l k m := by
  by_cases hm : (m+b)%2 = 0
  · obtain ⟨K,hK⟩ := large H hu v x
    obtain ⟨B,hB⟩ := large H hv u x
    obtain ⟨U,hU⟩ := H.cut u x
    obtain ⟨W,hW⟩ := H.cut v x
    refine sides V Y H.cut u v x (max K U) (max B W) k m ?_ ?_ l
    · intro i _ p j _ _ r hi
      rw [defect,hK i (by omega) (by omega),vanish_ordered v u _ _ _ i (fun t ht => hU _ (by omega)),
        smul_zero,sub_zero,sub_self]
    · intro i _ _ j _ p r hj
      rw [defect,hB j (by omega) (by omega),vanish_ordered u v _ _ _ j (fun t ht => hW _ (by omega)),
        reverse_iterate (derivative H per) u v,neg_smul,zero_sub,sub_self]
  unfold identity
  rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_zero_of_forall_eq_zero]
  · intro i
    have e : V.smul u (l+i) v ∈ g.twistedEigenspace 2 (a+b) := by
      rw [← phase_eq,pow_add]
      rw [← phase_eq] at hu hv
      exact multiply hu hv _
    rw [right,H.support _ _ e _ (by omega)]
    simp
  · intro i
    rw [left,H.support _ _ hv (m+i*2) (by omega),H.support _ _ hv (l*2+m-i*2) (by omega)]
    simp

theorem full (per : g^2 = 1) {a u} (hu : u ∈ g.twistedEigenspace 2 a)
    (v : A) (x : M) (l k m : ℤ) (hk : (k+a)%2 = 0) : identity V Y u v x l k m := by
  let p := (2:ℂ)⁻¹ • (v+g v)
  let q := (2:ℂ)⁻¹ • (v-g v)
  have sq : g (g v) = v := by rw [← Aut.mul_apply,← pow_two,per,Aut.one_apply]
  have hp : p ∈ g.twistedEigenspace 2 0 := by
    rw [← phase_eq,pow_zero,fixed]
    unfold p
    rw [map_smul,map_add,sq,add_comm]
  have hq : q ∈ g.twistedEigenspace 2 1 := by
    rw [← phase_eq,pow_one,(primitive (by decide : 0 < 2)).eq_neg_one_of_two_right,mem]
    unfold q
    rw [map_smul,map_sub,sq]
    module
  have e : v = p+q := by unfold p q;module
  rw [e]
  exact add_second H.cut (on_phase H per hu hp x l k m hk)
    (on_phase H per hu hq x l k m hk)

#print axioms full
end MonsterRoute.Fractional.Column.Boundary
