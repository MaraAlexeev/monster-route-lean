import MirrorLiveValues

/-! No analytic scalar is missing at an isolated position. There is
a unique nonzero reassociation scalar and a unique nonzero exchange
scalar. Matching them to a coherent system is a separate question. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.SkewIntertwiner VOA.Huang VOA.Huang.BraidingSkew Channels
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}

theorem unique_association (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW) (t : T.IsIrreducibleLW)
    (I : Op P T S) (J : Op Q R T) (H : Op N R S) (G : Op P Q N)
    (i : I ≠ 0) (j : J ≠ 0) (whereTo : Forced P Q N) (last : Spans H) (first : Spans G) :
    ∃ a : ℂ, a ≠ 0 ∧ Test a I J H G ∧ ∀ b, Test b I J H G → b = a := by
  obtain ⟨d,e⟩ := common_scalar su p q r s t I.property J.property H.property G.property
    (one_channel H G whereTo last first)
  obtain ⟨u,hu,v,hv,x,hx,f,hf,σ,z,lo,hi,live⟩ := product_live su p q r s t I J i j
  rw [e u hu v hv x hx f hf σ z lo hi] at live
  have nd := left_ne_zero_of_mul live
  refine ⟨d⁻¹,inv_ne_zero nd,⟨u,hu,v,hv,x,hx,f,hf,σ,z,lo,hi,right_ne_zero_of_mul live,?_⟩,?_⟩
  · rw [e u hu v hv x hx f hf σ z lo hi,inv_mul_cancel_left₀ nd]
  rintro b ⟨u,hu,v,hv,x,hx,f,hf,σ,z,lo,hi,n,h⟩
  rw [e u hu v hv x hx f hf σ z lo hi,← mul_assoc] at h
  exact mul_right_cancel₀ nd ((mul_right_cancel₀ n (h.trans (one_mul _).symm)).trans
    (inv_mul_cancel₀ nd).symm)

theorem unique_exchange (G : Op P Q N) (C : Op Q P N) (g : G ≠ 0) (c : C ≠ 0) (line : Spans C) :
    ∃ d : ℂ, d ≠ 0 ∧ SwapTest d G C ∧ ∀ b, SwapTest b G C → b = d := by
  let e := skewEquiv P.isMod Q.isMod N.isMod omegaPhase_succ omegaPhase_ne_zero
  obtain ⟨d,h⟩ := line (e G)
  have live : e G ≠ 0 := (map_ne_zero_iff e e.injective).mpr g
  have n : d ≠ 0 := by intro z;apply live;rw [h,z,zero_smul]
  have t : ∃ m v u, C.1 m v u ≠ 0 := by
    by_contra! z
    exact c (Subtype.ext (funext fun m => LinearMap.ext fun v => LinearMap.ext fun u => z m v u))
  obtain ⟨m,v,u,z⟩ := t
  have act : skewModes (Lm1 N.isMod.toWeakModule) omegaPhase G.1 = d • C.1 := congrArg Subtype.val h
  refine ⟨d,n,⟨m,v,u,z,by rw [act];rfl⟩,?_⟩
  intro b w
  have a := (swap_of_test line w).symm.trans act
  exact smul_left_injective ℂ z (congrArg (fun I => I m v u) a)

#print axioms unique_association
#print axioms unique_exchange
end MonsterRoute.Reflection.Single.Series
end
