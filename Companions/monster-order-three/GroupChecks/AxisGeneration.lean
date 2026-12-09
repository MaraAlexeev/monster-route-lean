import AxisClass

/-! # Generation by weight two

The frame-sector induction uses the stronger pre-Zhu results from ZhuGenSectors.
The final spanning argument adapts LeanVOA v1.1, VOA/Moonshine/AutSigma.lean.
Intersecting with the inverse image under triality makes that argument apply
to any mode-closed subspace containing the vacuum and weight two.
-/
namespace MonsterRoute.AxisClass
noncomputable section

open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.SigmaExist
open VOA.Moonshine.M8hKey VOA.Moonshine.SigmaAssemble VOA.AutGen VOA.Moonshine.FockSpan
open VOA.Moonshine.TrialityTw VOA.Moonshine.ZhuGen

local instance frameAdd : AddCommGroup V0Sub.carrier := @Submodule.addCommGroup ℂ VPlus Complex.instRing _ _ V0Sub.carrier
set_option maxHeartbeats 800000
set_option Elab.async false

theorem frame_generated (S : Submodule ℂ V0Sub.carrier)
    (vac : V0P.vacuum ∈ S) (two : V0P.grading 2 ≤ S)
    (closed : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, V0P.smul a n b ∈ S) :
    S = ⊤ := by
  have lower := v0LowerSpanned_of_sectors fockSpanned excitedSpanned
    (groundSpanned_of_lattice fockSpanned excitedSpanned groundLattice)
  have key : ∀ N : ℕ, ∀ k : ℤ, k < N → V0P.grading k ≤ S := by
    intro N
    induction N with
    | zero =>
      intro k hk
      rw [V0P.positivity k (by omega)]
      exact bot_le
    | succ N ih =>
      intro k hk
      rcases lt_or_ge k 3 with h | h
      · by_cases hn : k < 0
        · rw [V0P.positivity k hn]
          exact bot_le
        interval_cases k
        · rw [V0P.vacuum_grade, Submodule.span_le]
          rintro _ rfl
          exact vac
        · rw [V0P_grading_one]
          exact bot_le
        · exact two
      refine (lower k h).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨p,q,m,hp,hq,_,_,a,ha,b,hb,rfl⟩
      exact closed _ (ih p (by omega) ha) _ (ih q (by omega) hb) m
  rw [eq_top_iff, ← V0P.isInternal.submodule_iSup_eq_top, iSup_le_iff]
  exact fun k => key (k.toNat + 1) k (by omega)

theorem frame_inside (S : Submodule ℂ Vnat) (vac : VnatVOA.vacuum ∈ S)
    (two : VnatVOA.grading 2 ≤ S)
    (closed : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, VnatVOA.smul a n b ∈ S) :
    ∀ u ∈ V0Sub.carrier, ((u, 0) : Vnat) ∈ S := by
  let f := (LinearMap.inl ℂ VPlus TP).comp V0Sub.carrier.subtype
  have top : S.comap f = ⊤ := by
    apply frame_generated
    · exact vac
    · intro a ha
      have hx := mem_V0P_grading_iff.mp ha
      exact two (mem_gradingNat.mpr ⟨hx, Submodule.zero_mem _⟩)
    · intro a ha b hb n
      have h := closed ((a.val,0) : Vnat) ha ((b.val,0) : Vnat) hb n
      rw [VnatVOA_smul_inl, map_zero] at h
      exact h
  intro u hu
  change (⟨u,hu⟩ : V0Sub.carrier) ∈ S.comap f
  rw [top]
  exact Submodule.mem_top

theorem triality_generate (S : Submodule ℂ Vnat)
    (vac : VnatVOA.vacuum ∈ S) (two : VnatVOA.grading 2 ≤ S)
    (hclosed : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, VnatVOA.smul a n b ∈ S)
    (hsig : ∀ a ∈ S, sigmaEquiv a ∈ S) : S = ⊤ := by
    have hx : ((0, xGen) : Vnat) ∈ S := by
      apply two
      apply mem_gradingNat.mpr
      refine ⟨Submodule.zero_mem _, ?_⟩
      rw [Int.cast_ofNat]
      exact x0T_mem_weight _
    have hV0 := frame_inside S vac two hclosed
    -- `0 × T_s⁺ ⊆ S`
    have hTs : ∀ y ∈ TPframe Dnat.s, ((0, y) : Vnat) ∈ S := by
      intro y hy
      rw [← span_smul_frameX0T (tF_mem Dnat.s) (tF_ne Dnat.s)] at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, hu, n, rfl⟩ := hz
        have h1 : VnatVOA.smul ((u, 0) : Vnat) n ((0, xGen) : Vnat)
            = ((0, mode (plusModule.YM u) n xGen) : Vnat) := by
          rw [VnatVOA_smul_inl, PreVertexAlgebra.smul_zero_right]
        change ((0, mode (plusModule.YM u) n xGen) : Vnat) ∈ S
        rw [← h1]
        refine hclosed _ (hV0 u ?_) _ hx n
        rw [V0Sub_carrier]; exact hu
      | zero => exact S.zero_mem
      | add a b _ _ ha hb =>
        have := S.add_mem ha hb
        rwa [Prod.mk_add_mk, add_zero] at this
      | smul c a _ ha =>
        have := S.smul_mem c ha
        rwa [Prod.smul_mk, smul_zero] at this
    -- `V₃⁺ × 0 ⊆ S`
    have hV3 : ∀ v ∈ frameSector 1, ((v, 0) : Vnat) ∈ S := by
      intro v hv
      have hΦ := Dnat.Φ_mem v hv
      have h1 : sigmaEquiv ((0, Dnat.Φ v) : Vnat) = ((v, 0) : Vnat) := by
        rw [sigmaEquiv_apply, sigNat_Ts Dnat hΦ, Dnat.ΨΦ v hv]
      rw [← h1]
      exact hsig _ (hTs _ hΦ)
    -- `V_Λ⁺ × 0 ⊆ S`
    have hU : ∀ v : VPlus, ((v, 0) : Vnat) ∈ S := by
      intro v
      have hv : v ∈ V0Sub.carrier ⊔ frameSector 1 := by
        rw [V0_isCompl.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      have := S.add_mem (hV0 a ha) (hV3 b hb)
      rwa [Prod.mk_add_mk, add_zero] at this
    -- `0 × T⁺ ⊆ S`
    have hT : ∀ t : TP, ((0, t) : Vnat) ∈ S := by
      intro t
      have ht : t ∈ Submodule.span ℂ {x : TP | ∃ (u : SkewVP) (n : ℤ) (i : Unit),
          x = mode (plusModule.YM u) n ((fun _ : Unit => xGen) i)} := by
        rw [modeSpan_x0T (tF_ne Dnat.s)]; exact Submodule.mem_top
      induction ht using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, n, -, rfl⟩ := hz
        have h1 : VnatVOA.smul ((u, 0) : Vnat) n ((0, xGen) : Vnat)
            = ((0, mode (plusModule.YM u) n xGen) : Vnat) := by
          rw [VnatVOA_smul_inl, PreVertexAlgebra.smul_zero_right]
        rw [← h1]
        exact hclosed _ (hU u) _ hx n
      | zero => exact S.zero_mem
      | add a b _ _ ha hb =>
        have := S.add_mem ha hb
        rwa [Prod.mk_add_mk, add_zero] at this
      | smul c a _ ha =>
        have := S.smul_mem c ha
        rwa [Prod.smul_mk, smul_zero] at this
    apply eq_top_iff.mpr
    intro u _
    have hu : u ∈ S := by
      obtain ⟨a, t⟩ := u
      have := S.add_mem (hU a) (hT t)
      rwa [Prod.mk_add_mk, add_zero, zero_add] at this
    exact hu

theorem generated (S : Submodule ℂ Vnat)
    (vac : VnatVOA.vacuum ∈ S) (two : VnatVOA.grading 2 ≤ S)
    (closed : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, VnatVOA.smul a n b ∈ S) : S = ⊤ := by
  let T := S ⊓ S.comap sigmaEquiv.toLinearMap
  have top : T = ⊤ := by
    apply triality_generate
    · refine ⟨vac, ?_⟩
      change sigmaAut VnatVOA.vacuum ∈ S
      rw [sigmaAut.map_vacuum]
      exact vac
    · intro x hx
      exact ⟨two hx, two (Aut.map_grading sigmaAut hx)⟩
    · intro a ha b hb n
      refine ⟨closed a ha.1 b hb.1 n, ?_⟩
      change sigmaAut (VnatVOA.smul a n b) ∈ S
      rw [Aut.map_smul]
      exact closed _ ha.2 _ hb.2 n
    · intro a ha
      refine ⟨ha.2, ?_⟩
      change sigmaEquiv (sigmaEquiv a) ∈ S
      rw [sigmaEquiv_apply, sigmaEquiv_apply, sigNat_invol]
      exact ha.1
  exact eq_top_iff.mpr (top ▸ (inf_le_left : T ≤ S))

#print axioms frame_generated
#print axioms generated
end
end MonsterRoute.AxisClass

namespace MonsterRoute.AxisClass
noncomputable section
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.MonsterGriess
open VOA.Moonshine.MonsterAction VOA.Moonshine.GriessDictionary
open CFSG.Monster.B.Short
local instance weightAdd : AddCommGroup W := @Submodule.addCommGroup ℂ Vnat Complex.instRing _ _ (VnatVOA.grading 2)
set_option maxHeartbeats 850000
set_option Elab.async false

/-- Three interpolation vectors and the axis span each input. -/
theorem cubic_span {M : Type*} [AddCommGroup M] [Module ℂ M] (X : M →ₗ[ℂ] M)
    (a x : M) (ha : X a = (16 : ℂ) • a) (c : ℂ)
    (hc : X (X (X x)) = (9/2 : ℂ) • X (X x) - (2 : ℂ) • X x + c • a)
    (S : Submodule ℂ M) (sa : a ∈ S)
    (s0 : ∀ v, X v = (0 : ℂ) • v → v ∈ S)
    (ss : ∀ v, X v = (1/2 : ℂ) • v → v ∈ S)
    (s4 : ∀ v, X v = (4 : ℂ) • v → v ∈ S) :
    x ∈ S := by
  let y := X (X x) - (9/2 : ℂ) • X x + (2 : ℂ) • x - (c/16) • a
  let z := X (X x) - (4 : ℂ) • X x - (2*c/31) • a
  let w := X (X x) - (1/2 : ℂ) • X x - (c/12) • a
  have hy : y ∈ S := s0 _ (by
    simp only [y, map_sub, map_add, map_smul, ha, hc]
    module)
  have hz : z ∈ S := ss _ (by
    simp only [z, map_sub, map_smul, ha, hc]
    module)
  have hw : w ∈ S := s4 _ (by
    simp only [w, map_sub, map_smul, ha, hc]
    module)
  have he : x = (1/2 : ℂ) • y - (4/7 : ℂ) • z + (1/14 : ℂ) • w +
      (c/32 - (4/7)*(2*c/31) + c/168) • a := by
    dsimp [y,z,w]
    module
  rw [he]
  exact S.add_mem (S.add_mem (S.sub_mem (S.smul_mem _ hy) (S.smul_mem _ hz))
    (S.smul_mem _ hw)) (S.smul_mem _ sa)

theorem transported_cubic (g : R) (u : SpaceB) : ∃ c : ℚ,
    gmul (rationalAxis g) (gmul (rationalAxis g) (gmul (rationalAxis g) u)) -
      (9/2 : ℚ) • gmul (rationalAxis g) (gmul (rationalAxis g) u) +
      (2 : ℚ) • gmul (rationalAxis g) u = c • rationalAxis g := by
  obtain ⟨v, rfl⟩ := g.val.surjective u
  have h := CFSG.Monster.Griess.cubicQ_axis_eq isShortCoord_rStar v
  rw [CFSG.Monster.Griess.cubicQ_apply] at h
  have e := congrArg g.val h
  simp only [map_sub, map_add, map_smul, (CFSG.Monster.Griess.mem_AutO.mp g.property).1] at e
  rw [sameProduct] at e
  exact ⟨_, e⟩

theorem weight_two_span (g : R) (S : Submodule ℂ W)
    (sa : axis g ∈ S)
    (s0 : ∀ v, VnatVOA.griessMul (axis g) v = (0 : ℂ) • v → v ∈ S)
    (ss : ∀ v, VnatVOA.griessMul (axis g) v = (1/16 : ℂ) • v → v ∈ S)
    (s4 : ∀ v, VnatVOA.griessMul (axis g) v = (1/2 : ℂ) • v → v ∈ S) :
    S = ⊤ := by
  let a := griessNat (rationalAxis g)
  let X := ConwayNorton.M8.vnatGriessBilin a
  have e8 : a = (8 : ℂ) • axis g := by
    rw [axis, smul_smul]
    norm_num [a]
  have eX (v : W) : VnatVOA.griessMul (axis g) v = (1/8 : ℂ) • X v := by
    change ConwayNorton.M8.vnatGriessBilin ((1/8 : ℂ) • a) v = _
    rw [LinearMap.map_smul₂]
  have ha : X a = (16 : ℂ) • a := by
    unfold X
    rw [e8, LinearMap.map_smul₂, map_smul, ConwayNorton.M8.vnatGriessBilin_apply,
      (axis_normalization g).1]
    module
  have mem (u : SpaceB) : griessNat u ∈ S := by
    obtain ⟨c,hc⟩ := transported_cubic g u
    refine cubic_span (M := W) X a (griessNat u) ha (c : ℂ) ?_ S (e8.symm ▸ S.smul_mem (8 : ℂ) sa)
      (fun v h => s0 v (by rw [eX, h]; module))
      (fun v h => ss v (by rw [eX, h]; module))
      (fun v h => s4 v (by rw [eX, h]; module))
    have h := congrArg griessNat hc
    simp only [map_sub, map_add, griessNat_smul, griessNat_gmul] at h
    push_cast at h
    simp only [X, a, ConwayNorton.M8.vnatGriessBilin_apply]
    linear_combination (norm := module) h
  apply eq_top_iff.mpr
  intro x hxTop
  clear hxTop
  obtain ⟨t,rfl⟩ := griessIso.surjective x
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | tmul z u => rw [griessIso_tmul_smul]; exact S.smul_mem _ (mem u)

#print axioms cubic_span
#print axioms transported_cubic
#print axioms weight_two_span
end
end MonsterRoute.AxisClass
