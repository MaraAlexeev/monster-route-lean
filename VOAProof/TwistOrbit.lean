import RotationFamily

/-! If the two character orbits were disjoint, the simultaneous
single-mode spanning theorem would separate them. The character sum
rules this out, even if either orbit has repetitions. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical VOA.LatGen VOA.Moonshine
open VOA.IntegralLattice HeisenbergN
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "V" => leechVOA
local notation "L" => leech
local notation "E" => latChargeGen leech
local notation "Λ" => leech.carrier
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "bigr" => bigradα leech
variable {g : Aut leechVOA} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

theorem orbit_meets (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g)
    (lat : Lifts.Free g) (s t : Sample g N) :
    ∃ χ ψ : Characters g, Same (rotated s χ) (rotated t ψ) := by
  classical
  let _ := coin_finite lat
  let r : Bool → Sample g N := fun b => if b then s else t
  let A (b : Bool) := Finset.univ.image (fun χ : Characters g => (b,χ))
  have mem (b : Bool) (χ : Characters g) : (b,χ) ∈ A b :=
    Finset.mem_image.mpr ⟨χ,Finset.mem_univ _,rfl⟩
  by_contra! apart
  have disjoint : ∀ i ∈ A true, ∀ j ∈ A false, ¬ Same (family r i) (family r j) := by
    intro i hi j hj
    obtain ⟨χ,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hj
    exact apart χ ψ
  obtain ⟨y,hy,h⟩ := separate_families (family r) pos per (tuple (family r)) _ _ disjoint
  have e := balanced r pos per free hy.1
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,total_apply,total_apply] at e
  have left (χ : Characters g) : read (family r) y (true,χ) = 1 := by
    change (family r (true,χ)).read (y (true,χ)) = 1
    rw [h _ (mem true χ)]
    exact Sample.read_self _
  have right (χ : Characters g) : read (family r) y (false,χ) = 0 := by
    change (family r (false,χ)).read (y (false,χ)) = 0
    rw [hy.2 _ (mem false χ),map_zero]
  simp only [left,right,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,mul_zero] at e
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) e

open DoubleCover

theorem rotate_use (s : Sample g N) (χ : Characters g) {Y : Obj}
    (use : usesFirst s.twist Y) : usesFirst (rotated s χ).twist Y := by
  obtain ⟨z,a,⟨D⟩⟩ := use
  let j := restrict (turnMap χ) (turn_comm χ)
  have sur : Function.Surjective j.f :=
    restrict_surj _ _ (rotation χ).toLinearEquiv.bijective
  have ran (x) : z x = x ↔ x ∈ LinearMap.range (D.base.j.comp j).f := by
    rw [D.base.range]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := sur u
      exact ⟨v,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨j.f u,rfl⟩
  refine ⟨z,a,⟨⟨D.hn,D.period,D.primitive,⟨D.base.j.comp j,ran⟩,D.p,?_,
    D.eigen,D.inj,D.live,D.range⟩⟩⟩
  intro u i x
  have h := D.intertwine (j.f u) i x
  unfold firstModes at h
  dsimp only [j] at h
  rw [restrict_val] at h
  exact h

/-- The fixed lattice symmetry determines the destination whenever
a current-free construction exists. The competing target can be arbitrary. -/
theorem one_destination (Y : Obj) (q : Y.quiet) {e : ExtendsFixed g Y.V}
    (cy : Cyclic N e) : (targets g N).Subsingleton := by
  have free : FreeCurrents g := by
    intro x hx fix
    by_contra nz
    exact fixed_survives e hx nz fix q
  have per : g^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  intro a ha b hb
  obtain ⟨s,A,hA,rfl,us⟩ := sample_exists ha
  obtain ⟨t,B,hB,rfl,ut⟩ := sample_exists hb
  obtain ⟨χ,ψ,h⟩ := orbit_meets (lt_trans zero_lt_one cy.1) per free (Lifts.free_of_quiet e q) s t
  exact same_target h hA hB (rotate_use s χ us) (rotate_use t ψ ut)

#print axioms orbit_meets
#print axioms one_destination
end MonsterRoute.Fractional
