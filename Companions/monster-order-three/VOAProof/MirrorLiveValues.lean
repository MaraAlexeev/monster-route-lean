import MirrorDetectSeries
import MirrorTestsOnly

/-! A nonzero pair of ordinary arrows admits a homogeneous matrix
test with nonzero exterior value. Simplicity gives spanning by the
inner coefficients. Analytic uniqueness then detects the product. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.Huang VOA.Huang.MatrixCoeff VOA.Huang.FusionTop Channels Crossing
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}

private theorem sums {ι M : Type} [AddCommGroup M] [Module ℂ M] (p : Submodule ℂ M)
    (f : ι → M) (h : ∀ i, f i ∈ p) : (∑ᶠ i, f i) ∈ p := by
  by_cases l : (Function.support f).Finite
  · rw [finsum_eq_sum f l]
    exact Submodule.sum_mem _ fun i _ => h i
  rw [finsum_of_infinite_support l]
  exact p.zero_mem

theorem coefficient_span (J : Op Q R T) (live : J ≠ 0) (simple : T.IsIrreducibleLW) :
    Submodule.span ℂ {y | ∃ b v x, y = J.1 b v x} = ⊤ := by
  let B := Submodule.span ℂ {y | ∃ b v x, y = J.1 b v x}
  have mem (b v x) : J.1 b v x ∈ B := Submodule.subset_span ⟨b,v,x,rfl⟩
  let W : WeakModule.Submodule' T.isMod.toWeakModule :=
    { carrier := B
      act_mem := by
        intro u k y m
        refine Submodule.span_induction (p := fun z _ => mode (T.isMod.YM u) k z ∈ B)
          ?_ (by simp) (fun _ _ _ _ a b => by rw [map_add];exact B.add_mem a b)
          (fun c _ _ a => by rw [map_smul];exact B.smul_mem c a) m
        rintro _ ⟨b,v,x,rfl⟩
        rw [← sub_add_cancel (mode (T.isMod.YM u) k (J.1 b v x))
          (J.1 b v (mode (R.isMod.YM u) k x)),J.property.commutator]
        exact B.add_mem (sums B _ (fun _ => B.smul_mem _ (mem _ _ _))) (mem _ _ _) }
  rcases simple.2 W with e|e
  · exfalso
    apply live
    refine Subtype.ext (funext fun b => LinearMap.ext fun v => LinearMap.ext fun x => ?_)
    have m := mem b v x
    rw [show B = ⊥ from e,Submodule.mem_bot] at m
    exact m
  exact e

theorem product_coefficient (I : Op P T S) (J : Op Q R T) (i : I ≠ 0) (j : J ≠ 0)
    (t : T.IsIrreducibleLW) :
    ∃ u ∈ vectors P, ∃ v ∈ vectors Q, ∃ x ∈ vectors R, ∃ f ∈ dual S, ∃ a b,
      prodCoeff I.1 J.1 f u v x a b ≠ 0 := by
  by_contra! h
  have z (a b u v x) : I.1 a u (J.1 b v x) = 0 := by
    induction u using induction_weight (A₁ := P.isMod) with
    | h0 => simp
    | hadd _ _ m n => simp [m,n]
    | hhom α u hu =>
      induction v using induction_weight (A₁ := Q.isMod) with
      | h0 => simp
      | hadd _ _ m n => simp [m,n]
      | hhom β v hv =>
        induction x using induction_weight (A₁ := R.isMod) with
        | h0 => simp
        | hadd _ _ m n => simp [m,n]
        | hhom γ x hx =>
          exact separates S _ _ fun f hf =>
            (h u ⟨α,hu⟩ v ⟨β,hv⟩ x ⟨γ,hx⟩ f hf a b).trans (map_zero f).symm
  apply i
  refine Subtype.ext (funext fun a => LinearMap.ext fun u => LinearMap.ext fun y => ?_)
  have e : Submodule.span ℂ {z | ∃ b v x, z = J.1 b v x} ≤ LinearMap.ker (I.1 a u) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b,v,x,rfl⟩
    exact z a b u v x
  rw [coefficient_span J j t] at e
  exact e (show y ∈ (⊤ : Submodule ℂ T.carrier) from Submodule.mem_top)

theorem product_live (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW) (t : T.IsIrreducibleLW)
    (I : Op P T S) (J : Op Q R T) (i : I ≠ 0) (j : J ≠ 0) :
    ∃ u ∈ vectors P, ∃ v ∈ vectors Q, ∃ x ∈ vectors R, ∃ f ∈ dual S, ∃ σ,
      ∃ z : ℝ, 1 < z ∧ z < 2 ∧ complete (fun a => prodCoeff I.1 J.1 f u v x a (σ-a)) z ≠ 0 := by
  obtain ⟨u,hu,v,hv,x,hx,f,hf,a,b,n⟩ := product_coefficient I J i j t
  refine ⟨u,hu,v,hv,x,hx,f,hf,a+b,?_⟩
  obtain ⟨α,hu⟩ := hu
  obtain ⟨β,hv⟩ := hv
  obtain ⟨γ,hx⟩ := hx
  let m := P.h+T.h-S.h
  have e := aligned I.property m 0 (by simp [m]) (fun k => prodCoeff I.1 J.1 f u v x k (a+b-k))
    (fun _ z => by rw [prodCoeff,z,map_zero])
  refine detect_exterior e ?_ ?_
  · convert product_regular su.c2Cofinite p q r s hu hv hx f (a+b) (a+b-m+1)
      I.property J.property using 1
    funext k
    push_cast
    ring_nf
  · by_contra! h
    have z : prodCoeff I.1 J.1 f u v x a (a+b-a) = 0 := by
      by_cases w : a ∈ Set.range (fun k : ℤ => m-k-1)
      · obtain ⟨k,w⟩ := w
        simpa only [w] using h k
      exact e.2 a w
    exact n (by simpa using z)

#print axioms coefficient_span
#print axioms product_live
end MonsterRoute.Reflection.Single.Series
end
