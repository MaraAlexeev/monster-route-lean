import MoonshineStep
import TwistedSimple
import TwistedWeights

/-! The order-two twisted-sector construction. This describes the operation
on the intended domain. Strong rationality and holomorphicity of the objects
are separate domain conditions. The projection identifies the odd summand
of the target with exactly the integral part of an irreducible twisted module. -/
noncomputable section
namespace MonsterRoute
open VOA
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

def InvolutionConstruction (g : Aut V) (e : ExtendsFixed g W) : Prop :=
  orderOf g = 2 ∧ W.IsSimple ∧
  ∃ (M : Type) (_add : AddCommGroup M) (_mod : @Module ℂ M _ _add.toAddCommMonoid) (T : TwistedModule g 2 M),
    (∀ S : Submodule ℂ M, (∀ u k x, x ∈ S → T.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
    (∃ a : ℕ, 0 < a ∧ T.weight ((a:ℂ)/2) ≠ ⊥ ∧
      ∀ z, T.weight z ≠ ⊥ → ∃ d : ℕ, z = (a:ℂ)/2 + (d:ℂ)/2) ∧
    ∃ (z : Aut W) (p : B →ₗ[ℂ] M),
      orderOf z = 2 ∧
      (∀ x, z x = x ↔ x ∈ LinearMap.range e.f) ∧
      LinearMap.ker p = LinearMap.range e.f ∧
      LinearMap.range p = ⨆ n : ℤ, T.weight (n:ℂ) ∧
      (∀ x, p (z x) = -p x) ∧
      (∀ u n x, p (W.smul (e.f u) n x) = T.YM u.val (2*n) (p x))

open VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.LatticeTwisted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def signLinear : Vnat ≃ₗ[ℂ] Vnat where
  toFun x := (x.1,-x.2)
  invFun x := (x.1,-x.2)
  left_inv := fun x => Prod.ext rfl (neg_neg x.2)
  right_inv := fun x => Prod.ext rfl (neg_neg x.2)
  map_add' := fun x y => Prod.ext rfl (neg_add x.2 y.2)
  map_smul' := fun c x => Prod.ext rfl (smul_neg c x.2).symm

private theorem negMode {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (f : X →ₗ[ℂ] FormalDist (Y →ₗ[ℂ] Z)) (x : X) (n : ℤ) (y : Y) :
    mode (f (-x)) n y = -(mode (f x) n y) := by
  rw [← neg_one_smul ℂ x,map_smul,mode_smul,LinearMap.smul_apply,neg_one_smul]

private theorem bothNeg {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (f : X →ₗ[ℂ] FormalDist (Y →ₗ[ℂ] Z)) (x : X) (n : ℤ) (y : Y) :
    mode (f (-x)) n (-y) = mode (f x) n y := by
  rw [negMode,map_neg,neg_neg]

private theorem negZeroTP : -(0 : TP) = 0 := @neg_zero (↥TP) _

def moonSign : Aut VnatVOA where
  toLinearEquiv := signLinear
  map_vacuum := by apply Prod.ext; rfl; exact negZeroTP
  map_omega := by apply Prod.ext; rfl; exact negZeroTP
  map_smul' := by
    intro x n y
    change signLinear (mode (VnatAxioms.YN x) n y) =
      mode (VnatAxioms.YN (x.1,-x.2)) n (y.1,-y.2)
    rw [VnatAxioms.mode_YN,VnatAxioms.mode_YN]
    have b : mode (leechWbar (-x.2)) n (-y.2) = mode (leechWbar x.2) n y.2 := by
      exact bothNeg (X := ↥TP) (Y := ↥TP) (Z := SkewVP) VnatAxioms.wbarL x.2 n y.2
    have s : mode (leechWsk (-x.2)) n y.1 = -(mode (leechWsk x.2) n y.1) :=
      negMode (X := ↥TP) (Y := SkewVP) (Z := ↥TP) leechWskLin x.2 n y.1
    exact Prod.ext (congrArg (_ + ·) b.symm)
      ((neg_add _ _).trans (congrArg₂ (· + ·) s.symm (map_neg (mode (plusModule.YM x.1) n) y.2).symm))

theorem neg_fixed_zero {X : Type} [AddCommGroup X] [Module ℂ X] (x : X) (h : -x = x) : x = 0 := by
  have t : (2:ℂ) • x = 0 := by rw [two_smul]; exact (congrArg (· + x) h).symm.trans (neg_add_cancel x)
  exact (smul_eq_zero.mp t).resolve_left two_ne_zero

theorem sign_fixed (x : Vnat) :
    moonSign x = x ↔ x ∈ LinearMap.range inversionEmbedding.f := by
  constructor
  · intro h
    have t : -x.2 = x.2 := congrArg Prod.snd h
    exact ⟨x.1,Prod.ext rfl (neg_fixed_zero x.2 t).symm⟩
  · rintro ⟨u,rfl⟩
    change (u,-(0:TP)) = (u,(0:TP))
    exact Prod.ext rfl negZeroTP

theorem sign_order : orderOf moonSign = 2 := by
  apply orderOf_eq_prime_iff.mpr
  constructor
  · rw [pow_two]
    apply Aut.ext
    apply LinearEquiv.ext
    intro x
    change (x.1,- -x.2) = x
    exact Prod.ext rfl (neg_neg x.2)
  · intro h
    have sub : Subsingleton TP := by
      have z (t : TP) : t = 0 := by
        have eq : moonSign ((0,t) : Vnat) = ((0,t) : Vnat) := by rw [h]; rfl
        exact neg_fixed_zero t (congrArg Prod.snd eq)
      exact ⟨fun x y => (z x).trans (z y).symm⟩
    have a := finrank_plusModule_weight_two
    rw [Module.finrank_zero_of_subsingleton] at a
    contradiction

def projectTw : Vnat →ₗ[ℂ] Tw := TP.subtype.comp (LinearMap.snd ℂ _ _)

theorem project_ker : LinearMap.ker projectTw = LinearMap.range inversionEmbedding.f := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    have z : x.2 = 0 := Subtype.ext h
    exact ⟨x.1,Prod.ext rfl z.symm⟩
  · rintro ⟨u,rfl⟩; rfl

theorem project_range : LinearMap.range projectTw = TP := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩; exact x.2.property
  · intro x hx; exact ⟨(0,⟨x,hx⟩),rfl⟩

theorem inversion_construction : InvolutionConstruction leechTheta inversionEmbedding := by
  refine ⟨inversion_period,VnatVOA_isSimple,Tw,inferInstance,inferInstance,leechTwistedModule,
    Twist.irreducible,⟨3,by decide,?_,?_⟩,moonSign,projectTw,sign_order,sign_fixed,
    project_ker,project_range.trans Twist.integral_part.symm,fun _ => rfl,?_⟩
  · norm_num
    intro h
    have t := Twist.ground_dim
    rw [h] at t
    simp at t
  · norm_num
    exact Twist.spectrum
  · intro u n x
    change ((VnatVOA.smul (u,0) n (x.1,x.2)).2 : Tw) = _
    rw [VnatVOA_smul_inl]
    exact mode_plusModule u n x.2

#print axioms sign_order
#print axioms inversion_construction
end MonsterRoute
