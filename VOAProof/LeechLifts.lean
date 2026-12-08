import LeechPeriod
import Mathlib.Algebra.Category.Grp.Injective
import VOA.Moonshine.LatticeGradedDim

/-! Two lifts with the same fixed-point-free lattice action differ by
a character. Extend it along σ − 1 to get an actual conjugating symmetry.
The basis images then give a finite set of representatives. -/
noncomputable section
namespace MonsterRoute.Canonical.Lifts
open VOA VOA.LatGen VOA.Moonshine VOA.AffineGeneral.LatticeLie HeisenbergN
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "Λ" => leech.carrier
local notation "E" => latChargeGen leech
local notation "H" => hSt leech
local notation "P" => coordEα leech
local notation "B" => leech.form
local notation "G" => Aut leechVOA

open VOA.IntegralLattice
local notation "C" => Additive ℂˣ

@[instance_reducible] private def divisible : DivisibleBy C ℤ := by
  letI : DivisibleBy C ℕ := divisibleByOfSMulRightSurj C ℕ (by
    intro n hn x
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul.val) (Nat.pos_of_ne_zero hn)
    have nz : v ≠ 0 := by
      intro h
      rw [h,zero_pow hn] at hv
      exact x.toMul.ne_zero hv.symm
    refine ⟨Additive.ofMul (Units.mk0 v nz),?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    change ((Units.mk0 v nz ^ n : ℂˣ) : ℂ) = _
    simpa using hv)
  exact AddGroup.divisibleByIntOfDivisibleByNat _

theorem extend_character {g : G} (free : Free g) (d : Λ →+ C) :
    ∃ c : Λ →+ C, ∀ a, c (image g a) - c a = d a := by
  let _ := divisible
  let f := (action g).toLinearMap - LinearMap.id
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a h
    exact free a (sub_eq_zero.mp h)
  obtain ⟨c,h⟩ := (Module.Baer.of_divisible C).injective.out f inj d.toIntLinearMap
  exact ⟨c.toAddMonoidHom,fun a => (map_sub c _ _).symm.trans (h a)⟩

private theorem quotient_mul {g k : G} (same : action g = action k) (a b : Λ) :
    scalar k (a+b) / scalar g (a+b) =
      scalar k a / scalar g a * (scalar k b / scalar g b) := by
  have t := factors k a b
  have p (x) : image g x = image k x := DFunLike.congr_fun same x
  rw [← p,← p] at t
  rw [div_mul_div_comm,div_eq_div_iff (scalar_ne _ _) (mul_ne_zero (scalar_ne _ _) (scalar_ne _ _))]
  apply mul_left_cancel₀ (latticeCocycle_ne_zero leech a b)
  linear_combination (scalar g a * scalar g b) * t - (scalar k a * scalar k b) * factors g a b

theorem same_lift_diagonal {g k : G} (free : Free g) (same : action g = action k) :
    ∃ u : G, (∀ a, image u a = a) ∧ ∀ x, u (g x) = k (u x) := by
  let d : Λ →+ C :=
    { toFun := fun a => Additive.ofMul (Units.mk0 (scalar k a / scalar g a)
        (div_ne_zero (scalar_ne _ _) (scalar_ne _ _)))
      map_zero' := by
        apply Additive.toMul.injective
        apply Units.ext
        change scalar k 0 / scalar g 0 = (1 : ℂ)
        simp
      map_add' := by
        intro a b
        apply Additive.toMul.injective
        apply Units.ext
        exact quotient_mul same a b }
  obtain ⟨c,h⟩ := extend_character free d
  let u : G := charAut leech c leech_even leech_posDef
  have diag (a) : u (E a) = charVal leech c a • E a := charLat_latStateGen leech c leech_posDef _ _
  have eq : u * g = k * u := by
    apply determines
    intro a
    have s := sub_eq_iff_eq_add.mp (h a)
    have t : charVal leech c (image g a) = scalar k a / scalar g a * charVal leech c a :=
      congrArg (fun x : C => x.toMul.val) s
    have p : image g a = image k a := DFunLike.congr_fun same a
    rw [Aut.mul_apply,Aut.mul_apply,on_exp,diag,map_smul,diag,map_smul,on_exp,smul_smul,smul_smul,t,p]
    congr 1
    field_simp [scalar_ne g a]
  refine ⟨u,fun a => image_spec _ ?_,fun x => congrArg (fun v : G => v x) eq⟩
  rw [diag]
  exact (chargeSec leech a).smul_mem _ (mem_chargeSec leech a _)

theorem same_lift {g k : G} (free : Free g) (same : action g = action k) :
    ∃ u : G, ∀ x, u (g x) = k (u x) := by
  obtain ⟨u,_,h⟩ := same_lift_diagonal free same
  exact ⟨u,h⟩

theorem exact_order {g : G} (free : Free g) : orderOf g = orderOf (action g) :=
  Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr ((period free _).mpr (pow_orderOf_eq_one _)))
    (orderOf_dvd_iff_pow_eq_one.mpr ((period free _).mp (pow_orderOf_eq_one _)))

theorem finite_actions : (Set.range action).Finite := by
  let b := latticeBasis leech
  let S := fun i => {a : Λ // B a a = B (b i) (b i)}
  let _ : ∀ i, Finite (S i) := fun i => (normEq_finite leech leech_posDef (B (b i) (b i))).to_subtype
  let f : Set.range action → ∀ i, S i := fun u i => ⟨u.val (b i),by
    obtain ⟨g,h⟩ := u.property
    rw [← h]
    exact pairing g _ _⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y h
  have p : x.val.toLinearMap = y.val.toLinearMap :=
    b.ext (fun i => congrArg Subtype.val (congrFun h i))
  exact Subtype.ext (LinearEquiv.ext (LinearMap.congr_fun p))

/-- Representatives can be chosen simultaneously, independently of
the twisted modules and target algebras. -/
theorem representatives :
    ∃ S : Set G, S.Finite ∧ (∀ k ∈ S, Free k) ∧
      ∀ g, Free g → ∃ k ∈ S, orderOf g = orderOf (action k) ∧
        ∃ u : G, ∀ x, u (g x) = k (u x) := by
  classical
  let pick (a : Set.range action) := a.property.choose
  refine ⟨(Set.range pick) ∩ {g | Free g},?_,fun _ h => h.2,?_⟩
  · let _ := finite_actions.to_subtype
    exact (Set.finite_range pick).inter_of_left _
  intro g free
  let a : Set.range action := ⟨action g,g,rfl⟩
  have t : action (pick a) = action g := a.property.choose_spec
  refine ⟨pick a,⟨⟨a,rfl⟩,?_⟩,by rw [t,exact_order free],same_lift free t.symm⟩
  intro x h
  exact free x ((show image g x = image (pick a) x from DFunLike.congr_fun t.symm x).trans h)

#print axioms same_lift
#print axioms exact_order
#print axioms finite_actions
#print axioms representatives
end MonsterRoute.Canonical.Lifts
