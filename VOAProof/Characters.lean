import Cycles
import Identify

/-! Derive the toral return data from multiplicative eigencharacters.
For actual lattice character automorphisms the entire argument is unconditional. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.Moonshine VOA.CartanLattices VOA.LatGen Alcove
open Neighbour (weights weights_pair)

def fromPair (z : ℂˣ) (w : E) : E →+ Additive ℂˣ where
  toFun x := Additive.ofMul (z ^ B w x)
  map_zero' := by rw [map_zero,zpow_zero]; rfl
  map_add' := by intro x y; rw [map_add,zpow_add]; rfl

theorem logarithm (d : E →+ Additive ℂˣ) (k : ℕ) (pos : 0 < k)
    (torsion : ∀ i, (d (simple i)).toMul ^ k = 1) :
    ∃ z w, orderOf z = k ∧ d = fromPair z w := by
  let : NeZero k := ⟨pos.ne'⟩
  let z : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / k)) (Complex.exp_ne_zero _)
  have prim : IsPrimitiveRoot z k := IsPrimitiveRoot.coe_units_iff.mp
    (Complex.isPrimitiveRoot_exp k pos.ne')
  have powers (i : Fin 8) : ∃ n : ℕ, z ^ n = (d (simple i)).toMul := by
    obtain ⟨n,_,e⟩ := (Complex.isPrimitiveRoot_exp k pos.ne').eq_pow_of_pow_eq_one
      (ξ := ((d (simple i)).toMul : ℂ)) (by rw [← Units.val_pow_eq_pow_val,torsion,Units.val_one])
    exact ⟨n,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)⟩
  choose n hn using powers
  let w := ∑ i, (n i : ℤ) • weights i
  have eq (i) : d (simple i) = fromPair z w (simple i) := by
    have t : B w (simple i) = (n i : ℤ) := by
      simp only [w,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,weights_pair]
      simp
    change d (simple i) = Additive.ofMul (z ^ B w (simple i))
    rw [t,zpow_natCast,hn]; rfl
  refine ⟨z,w,prim.eq_orderOf.symm,AddMonoidHom.ext (fun x => ?_)⟩
  rw [← basis_sum x]
  simp only [map_sum,map_zsmul,eq]

theorem separated_one {L : Type} [LieRing L] [LieAlgebra ℂ L] (f : Module.End ℂ L)
    {u v : L} (ne : ⁅u,v⁆ ≠ 0) : Separated f 1 u v := by
  let b := Module.Free.chooseBasis ℂ L
  have ex : ∃ i, b.repr ⁅u,v⁆ i ≠ 0 := by
    by_contra! h
    exact ne (b.repr.injective (by ext i; simp [h]))
  obtain ⟨i,h⟩ := ex
  exact ⟨b.coord i,h,by intros; omega⟩

theorem root_bracket (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
    (a : L.carrier) (ha : L.form a a = 2) :
    (latticeVOAGen L ev pd).smul (latChargeGen L a) 0 (latChargeGen L (-a)) ≠ 0 := by
  have hn : hSt L a ≠ 0 := by
    intro h
    have t := Qscr_hSt L pd a a
    rw [h,map_zero,ha] at t
    exact (smul_ne_zero (by norm_num : -((2:ℤ):ℂ) ≠ 0) (state_ne L one_ne_zero a)) t.symm
  have t := LinearMap.congr_fun (zeroMode_latChargeGen L ev pd a) (latChargeGen L (-a))
  rw [Qscr_latChargeGen_neg L ha] at t
  intro h
  exact smul_ne_zero (latticeCocycle_ne_zero L a (-a)) hn (t.symm.trans h)

def firstBlock : E →+ triple.carrier where
  toFun x := fun i => if i = 0 then x else 0
  map_zero' := by
    funext i
    change (if i = 0 then (0:E) else 0) = 0
    simp
  map_add' := by
    intro x y
    funext i
    change (if i = 0 then x+y else 0) = (if i = 0 then x else 0) + (if i = 0 then y else 0)
    split <;> simp

theorem first_norm (a : E) : triple.form (firstBlock a) (firstBlock a) = B a a := by
  change (∑ i : Fin 3, B (if i = 0 then a else 0) (if i = 0 then a else 0)) = _
  simp [Fin.sum_univ_three]

abbrev charG (d : triple.carrier →+ Additive ℂˣ) : Aut (start 3) :=
  charAut triple d (copies_even e8_even 3) (copies_pos e8_posDef 3)

theorem char_power (d : triple.carrier →+ Additive ℂˣ) (a : triple.carrier) (n : ℕ) :
    (charG d ^ n) (latChargeGen triple a) = charVal triple d a ^ n • latChargeGen triple a := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change charG d ((charG d ^ n) _) = _
    rw [ih,map_smul,← smul_smul]
    exact congrArg (_ • ·) (charLat_latStateGen triple d (copies_pos e8_posDef 3) _ a)

theorem character_cycle (d : triple.carrier →+ Additive ℂˣ) (pos : 0 < orderOf (charG d)) :
    ToralCycle (charG d) := by
  let n := orderOf (charG d)
  have torsion (i) : ((d.comp firstBlock) (simple i)).toMul ^ n = 1 := by
    let a := firstBlock (simple i)
    have t := char_power d a (orderOf (charG d))
    rw [pow_orderOf_eq_one] at t
    have eq : charVal triple d a ^ n = 1 :=
      smul_left_injective ℂ (state_ne triple one_ne_zero a) (t.symm.trans (one_smul ℂ _).symm)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact eq
  obtain ⟨z,w,hz,hd⟩ := logarithm _ n pos torsion
  refine ⟨1,n,w,z,by decide,pos,by rw [one_mul],hz,?_⟩
  intro a ha
  let b := firstBlock a
  have hb : triple.form b b = 2 := (first_norm a).trans ha
  have neg : triple.form (-b) (-b) = 2 := by simp [hb]
  let u : (start 3).grading 1 := ⟨latChargeGen triple b,
    latChargeGen_mem_grading_one triple (copies_even e8_even 3) (copies_pos e8_posDef 3) hb⟩
  let v : (start 3).grading 1 := ⟨latChargeGen triple (-b),
    latChargeGen_mem_grading_one triple (copies_even e8_even 3) (copies_pos e8_posDef 3) neg⟩
  have br : ⁅u,v⁆ ≠ 0 := fun h =>
    root_bracket triple (copies_even e8_even 3) (copies_pos e8_posDef 3) b hb (congrArg Subtype.val h)
  have eval (x) : charVal triple d (firstBlock x) = ((z ^ B w x : ℂˣ) : ℂ) :=
    congrArg (fun q : Additive ℂˣ => (q.toMul : ℂ)) (congrArg (fun d => d x) hd)
  have negval : charVal triple d (-b) = ((z ^ (-B w a) : ℂˣ) : ℂ) := by
    have t := eval (-a)
    rw [map_neg,map_neg] at t
    exact t
  refine ⟨u,v,separated_one _ br,?_,?_⟩
  · rw [pow_one,← eval]
    exact Subtype.ext (charLat_latStateGen triple d (copies_pos e8_posDef 3) _ b)
  · rw [pow_one,← negval]
    exact Subtype.ext (charLat_latStateGen triple d (copies_pos e8_posDef 3) _ (-b))

theorem character_bound (d : triple.carrier →+ Additive ℂˣ) (pos : 0 < orderOf (charG d))
    (e : ExtendsFixed (charG d) leechVOA) : 30 ≤ orderOf (charG d) := by
  obtain ⟨r,a,h,dvd⟩ := cycle_labels e (character_cycle d pos)
  exact (Route.cycle_bound h a pos dvd).1

/-- The minimum is attained among all finite lattice character actions
whose fixed algebra admits a conformal inclusion into the Leech theory. -/
theorem exact_character_minimum : IsLeast
    {n : ℕ | ∃ d : triple.carrier →+ Additive ℂˣ, 0 < orderOf (charG d) ∧
      n = orderOf (charG d) ∧ Nonempty (ExtendsFixed (charG d) leechVOA)} 30 := by
  refine ⟨⟨phase zeta,(show 0 < orderOf principalShift by rw [shift_period]; decide),
    shift_period.symm,⟨Neighbour.shiftEmbedding⟩⟩,?_⟩
  rintro _ ⟨d,pos,rfl,⟨e⟩⟩
  exact character_bound d pos e

#print axioms exact_character_minimum
#print axioms character_bound
end MonsterRoute
