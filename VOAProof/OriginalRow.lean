import FirstColumn
import ChargedInterior

/-! Include the ordinary row in the same indexing convention.
The original adjoint action is placed on the native grid. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


def ordinaryRow (g : Aut V) (pos : 0 < n) (sv : V.IsSimple) : Sample (g^0) n where
  carrier := A
  twist := zeroTwist g pos
  simple := by
    intro S h
    apply sv.2 S
    intro u x m hx
    have t : padded V n u (m*n) x ∈ S := h u _ x hx
    rw [padded_at pos] at t
    exact t
  w := 0
  low := zero_lower g pos
  x := V.vacuum
  mem := by
    change V.vacuum ∈ adjWeight V 0
    simpa only [Int.cast_zero] using (show V.vacuum ∈ adjWeight V ((0:ℤ):ℂ) by
      rw [adjWeight_cast]; exact V.vacuum_mem)
  ne := sv.vacuum_ne_zero

abbrev originalLift (g : Aut V) := g.toLinearEquiv.toLinearMap

theorem original_row (pos : 0 < n) (ord : orderOf g = n) (sv : V.IsSimple) :
    Row (ordinaryRow g pos sv) (originalLift g) := by
  refine row_of_lift (ordinaryRow g pos sv) (originalLift g) pos ord sv ?_ (x := V.vacuum) sv.vacuum_ne_zero g.map_vacuum
  constructor
  · change (originalLift g)^n = 1
    have p (m : ℕ) (x : A) : ((originalLift g)^m) x = (g^m) x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',End.mul_apply,ih,pow_succ' g,Aut.mul_apply]
        rfl
    ext x
    rw [p,← ord,pow_orderOf_eq_one]
    rfl
  · intro u k x
    change g (padded V n u k x) = padded V n (g u) k (g x)
    by_cases d : (n:ℤ) ∣ k
    · obtain ⟨m,rfl⟩ := d
      rw [mul_comm (n:ℤ),padded_at pos,padded_at pos]
      exact g.map_smul' u m x
    · rw [padded_off _ d,padded_off _ d,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  · intro h x hx
    change x ∈ adjWeight V h at hx
    revert hx x
    change ∀ x : A, x ∈ adjWeight V h → ((originalLift g)^0) x = PowerSectors.turn h • x
    intro x hx
    rw [pow_zero (originalLift g),End.one_apply]
    by_cases a : ∃ m : ℤ, (m:ℂ) = h
    · obtain ⟨m,rfl⟩ := a
      rw [PowerSectors.turn_int,one_smul]
    · rw [adjWeight_eq_bot V (not_exists.mp a),Submodule.mem_bot] at hx
      rw [hx,smul_zero]

theorem original_projection (sv : V.IsSimple) (pos : 0 < n) (pz : z^n = 1)
    (e : ExtendsFixed g W) (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ L : B →ₗ[ℂ] A,
      (∀ v, L (e.f v) = v.val) ∧
      LinearMap.range L = piece (ordinaryRow g pos sv) (originalLift g) ⟨0,pos⟩ ∧
      (∀ u m x, L (W.smul (e.f u) m x) = padded V n u.val ((n:ℤ)*m) (L x)) ∧
      (∀ x, L (z x) = (1:ℂ) • L x) ∧
      (∀ x, z x = (1:ℂ) • x → L x = 0 → x = 0) := by
  obtain ⟨J,left⟩ := pull_exists e
  let L := J.comp (avg z n 1)
  have fixed' (u) : e.f u ∈ part z 1 := fixed.mpr ((fx _).mpr ⟨u,rfl⟩)
  have back (u) : L (e.f u) = u.val := by
    rw [LinearMap.comp_apply,avg_self pos one_ne_zero (fixed' u),left]
  have range (x) := (fx _).mp (fixed.mp (avg_mem pz one_ne_zero (one_pow n) x))
  refine ⟨L,back,?_,?_,?_,?_⟩
  · unfold piece
    simp only [pow_zero]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨u,hu⟩ := range x
      change L x ∈ part g 1
      rw [LinearMap.comp_apply,← hu,left]
      exact fixed.mpr (u.property g (Subgroup.mem_zpowers g))
    · intro x hx
      let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨x,fixed_mem g (fixed.mp hx)⟩
      exact ⟨e.f u,back u⟩
  · intro u m x
    obtain ⟨v,hv⟩ := range x
    have a : e.f u ∈ part z (1:ℂ)⁻¹ := by rw [inv_one]; exact fixed' u
    rw [mul_comm (n:ℤ),padded_at pos,LinearMap.comp_apply,LinearMap.comp_apply,
      average_right a,← hv,← e.hom.map_smul,left,left]
    rfl
  · intro x
    have h := average_power (z := z) 1 n 1 x
    rw [pow_one,fixed.mp (avg_mem pz one_ne_zero (one_pow n) x)] at h
    rw [LinearMap.comp_apply,← h,one_smul]
    rfl
  · intro x hx eq
    rw [one_smul] at hx
    obtain ⟨v,rfl⟩ := (fx x).mp hx
    rw [back] at eq
    rw [show v = 0 from Subtype.ext eq,map_zero]

#print axioms original_row
#print axioms original_projection
end MonsterRoute.PowerSectors.Desc
end
