import ActualAxis

/-! # Lift the generating rational class and identify the full group -/

namespace MonsterRoute.AxisClass
noncomputable section
open VOA VOA.AutGen VOA.Moonshine VOA.Moonshine.AutMonster
open VOA.Moonshine.MonsterAction MonsterRoute.Ising
local instance weightAddLift : AddCommGroup W :=
  @Submodule.addCommGroup ℂ Vnat Complex.instRing _ _ (VnatVOA.grading 2)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1100000
set_option Elab.async false

variable (P : Spin.Compact) (g : R)

def letters : Set Vnat := {x | ∃ p, Moves VnatVOA (axis g : Vnat) p x}

include P in
theorem letters_generate (S : Submodule ℂ Vnat) (hs : letters g ⊆ S)
    (vac : VnatVOA.vacuum ∈ S)
    (closed : ∀ a ∈ S, ∀ b ∈ S, ∀ n, VnatVOA.smul a n b ∈ S) :
    S = ⊤ := by
  refine generated S vac ?_ closed
  have top : S.comap (VnatVOA.grading 2).subtype = ⊤ :=
    weight_two_span g _ (hs ⟨0,axis_moves _ _⟩)
      (fun x h => hs ⟨_,eigen_moves P g x Kind.zero h⟩)
      (fun x h => hs ⟨_,eigen_moves P g x Kind.spin h⟩)
      (fun x h => hs ⟨_,eigen_moves P g x Kind.energy h⟩)
  intro x hx
  change (⟨x,hx⟩ : W) ∈ S.comap (VnatVOA.grading 2).subtype
  rw [top]
  exact Submodule.mem_top

include P in
theorem complementary :
    IsCompl (sector VnatVOA (axis g : Vnat) 0) (sector VnatVOA (axis g : Vnat) 1) := by
  refine ⟨(geometry P g).disjoint (isAxis g), codisjoint_iff.mpr ?_⟩
  apply guards_span (vac_plus g)
  intro S h
  exact letters_generate P g S (fun _ ⟨p,hp⟩ => h _ _ hp)

abbrev sigma := signEquiv (complementary P g)

theorem plus_value {x : Vnat} (h : Moves VnatVOA (axis g : Vnat) 0 x) :
    sigma P g x = x := sign_plus (complementary P g) (h.mem (vac_plus g))

theorem minus_value {x : Vnat} (h : Moves VnatVOA (axis g : Vnat) 1 x) :
    sigma P g x = -x := sign_minus (complementary P g) (h.mem (vac_plus g))

include P in
theorem parity (x : W) {h : ℂ} {d : ℤ} {p : ZMod 2}
    (k : Kind h d) (hp : (d : ZMod 2) = p)
    (hx : VnatVOA.griessMul (axis g) x = h • x) :
    Moves VnatVOA (axis g : Vnat) p (x:Vnat) := by
  rw [← hp]
  exact eigen_moves P g x k hx

theorem preserve_omega : sigma P g VnatVOA.conformalVector = VnatVOA.conformalVector := by
  let w : W := ⟨VnatVOA.conformalVector,VnatVOA.conformal_mem⟩
  let X : W →ₗ[ℂ] W := ConwayNorton.M8.vnatGriessBilin (axis g)
  have h : X w = (2:ℂ) • axis g := by
    rw [show X w = VnatVOA.griessMul (axis g) w from rfl,vnat_griessMul_comm]
    apply Subtype.ext
    rw [VertexOperatorAlgebra.griessMul_coe,Submodule.coe_smul]
    have k := VnatVOA.L_zero_grading (axis g) (axis g).property
    rw [Int.cast_ofNat] at k
    exact k
  have k : VnatVOA.griessMul (axis g) (w - axis g) = (0:ℂ) • (w - axis g) := by
    change X (w - axis g) = _
    have idempotent : X (axis g) = (2:ℂ) • axis g := (axis_normalization g).1
    rw [map_sub,h,idempotent,sub_self,zero_smul]
  have mm : Moves VnatVOA (axis g : Vnat) 0 ((w-axis g : W):Vnat) :=
    parity P g (w-axis g) Kind.zero (by decide) k
  have m := plus_value P g mm
  change sigma P g ((w:Vnat) - (axis g:Vnat)) = (w:Vnat) - (axis g:Vnat) at m
  have add : sigma P g ((w:Vnat) - (axis g:Vnat)) =
      sigma P g (w:Vnat) - sigma P g (axis g:Vnat) :=
    map_sub (sigma P g) (w:Vnat) (axis g:Vnat)
  have fixed := plus_value P g (axis_moves VnatVOA (axis g:Vnat))
  rw [fixed] at add
  exact sub_left_inj.mp (add.symm.trans m)

def lift : Aut VnatVOA :=
  ofGenerators VnatVOA (sigma P g) (letters g) (letters_generate P g)
    (fun _ ⟨_,h⟩ => sign_cov (complementary P g) (vac_plus g) h)
    (sign_plus (complementary P g) (vac_plus g)) (preserve_omega P g)

theorem lift_value (x : W) : ((vnatWeightTwoRestrict (lift P g) x : W) : Vnat) =
    sigma P g (x : Vnat) := rfl

theorem restriction : (vnatWeightTwoRestrict (lift P g)).toLinearMap = axisSign (axis g) := by
  let f := (vnatWeightTwoRestrict (lift P g)).toLinearMap
  let t := axisSign (axis g)
  let S := LinearMap.ker (f - t)
  have hp (x : W) (hx : Moves VnatVOA (axis g : Vnat) 0 x) (he : axisSign (axis g) x = x) :
      x ∈ S := by
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero]
    apply Subtype.ext
    change ((vnatWeightTwoRestrict (lift P g) x : W) : Vnat) = ((axisSign (axis g) x : W) : Vnat)
    rw [lift_value,plus_value P g hx,he]
  have hm (x : W) (hx : Moves VnatVOA (axis g : Vnat) 1 x)
      (he : axisSign (axis g) x = (-1:ℂ) • x) : x ∈ S := by
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero]
    apply Subtype.ext
    change ((vnatWeightTwoRestrict (lift P g) x : W) : Vnat) = ((axisSign (axis g) x : W) : Vnat)
    rw [lift_value,minus_value P g hx,he,neg_one_smul]
    rfl
  have top : S = ⊤ := weight_two_span g S
    (hp _ (axis_moves _ _) ((four_signs _ _).2.2.2 (axis_normalization g).1))
    (fun x h => hp _ (parity P g x Kind.zero (by decide) h) ((four_signs _ _).1 h))
    (fun x h => hm _ (parity P g x Kind.spin (by decide) h) ((four_signs _ _).2.1 h))
    (fun x h => hp _ (parity P g x Kind.energy (by decide) h) ((four_signs _ _).2.2.1 h))
  have eq : f - t = 0 := LinearMap.ker_eq_top.mp top
  exact sub_eq_zero.mp eq

include P in
theorem from_compact : AxisLifts := fun g => ⟨lift P g,restriction P g⟩

include P in
theorem group_from_compact :
    Nonempty (MonsterGriess.AutO ≃* Aut VnatVOA) :=
  monster_group (from_compact P)

theorem axis_lifts : AxisLifts := from_compact compact

theorem exact_group :
    Nonempty (MonsterGriess.AutO ≃* Aut VnatVOA) :=
  monster_group axis_lifts

#print axioms letters_generate
#print axioms complementary
#print axioms lift
#print axioms restriction
#print axioms axis_lifts
#print axioms exact_group
#check exact_group
end
end MonsterRoute.AxisClass
