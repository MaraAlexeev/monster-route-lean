import MirrorLocalScalars

/-! Change the summation variable from intermediate weight to mode
number in the associator comparison. Both changes are bijections of ℂ,
so the same formula applies before invoking summability. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.Huang VOA.Huang.MatrixCoeff VOA.Huang.AssocTarget Channels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}
    (I : Op P T S) (J : Op Q R T) (H : Op N R S) (G : Op P Q N)
    (u : P.carrier) (v : Q.carrier) (x : R.carrier) (f : S.carrier →ₗ[ℂ] ℂ)
    (α β γ δ z : ℂ)

theorem product_coordinates :
    complete (fun a => prodCoeff I.1 J.1 f u v x a (α+β+γ-δ-2-a)) z =
      ∑' w : ℂ, f (I.1 (α+w-δ-1) u (J.1 (β+γ-w-1) v x)) * z^(δ-α-w) := by
  let e : ℂ ≃ ℂ :=
    ⟨fun w => α+w-δ-1,fun a => a-α+δ+1,fun _ => by dsimp;ring,fun _ => by dsimp;ring⟩
  unfold complete
  rw [← e.tsum_eq]
  refine tsum_congr fun w => ?_
  change f (I.1 (α+w-δ-1) u (J.1 (α+β+γ-δ-2-(α+w-δ-1)) v x)) *
    z^(-(α+w-δ-1)-1) = _
  rw [show α+β+γ-δ-2-(α+w-δ-1) = β+γ-w-1 by ring,show -(α+w-δ-1)-1 = δ-α-w by ring]

theorem iterate_coordinates :
    complete (fun a => iterCoeff H.1 G.1 f u v x a (α+β+γ-δ-2-a)) z =
      ∑' w : ℂ, f (H.1 (w+γ-δ-1) (G.1 (α+β-w-1) u v) x) * z^(w-α-β) := by
  let e : ℂ ≃ ℂ :=
    ⟨fun w => α+β-w-1,fun a => α+β-a-1,fun _ => by dsimp;ring,fun _ => by dsimp;ring⟩
  unfold complete
  rw [← e.tsum_eq]
  refine tsum_congr fun w => ?_
  change f (H.1 (α+β+γ-δ-2-(α+β-w-1)) (G.1 (α+β-w-1) u v) x) *
    z^(-(α+β-w-1)-1) = _
  rw [show α+β+γ-δ-2-(α+β-w-1) = w+γ-δ-1 by ring,show -(α+β-w-1)-1 = w-α-β by ring]

def Weighted (a : ℂ) (I : Op P T S) (J : Op Q R T) (H : Op N R S) (G : Op P Q N) : Prop :=
  ∀ α β γ δ u v x f, u ∈ P.isMod.weight α → v ∈ Q.isMod.weight β →
    x ∈ R.isMod.weight γ → SupportedAt S.isMod f δ → ∀ t : ℝ, 0 < t → t < 1 →
    (∑' w : ℂ, f (I.1 (α+w-δ-1) u (J.1 (β+γ-w-1) v x)) * (1+(t:ℂ))^(δ-α-w)) =
      a * ∑' w : ℂ, f (H.1 (w+γ-δ-1) (G.1 (α+β-w-1) u v) x) * (t:ℂ)^(w-α-β)

theorem weighted_exterior {a : ℂ} (nz : a ≠ 0) (h : Weighted a I J H G) :
    Exterior (P := P) (Q := Q) (R := R) (S := S) (T := T) (N := N)
      a⁻¹ I.1 J.1 H.1 G.1 := by
  rintro u ⟨α,hu⟩ v ⟨β,hv⟩ x ⟨γ,hx⟩ f ⟨δ,hf⟩ σ z lo hi
  by_cases e : σ = α+β+γ-δ-2
  · subst σ
    have k := h α β γ δ u v x f hu hv hx hf (z-1) (by linarith) (by linarith)
    rw [Complex.ofReal_sub,Complex.ofReal_one,show 1+((z:ℂ)-1) = z by ring] at k
    rw [product_coordinates,iterate_coordinates,k,inv_mul_cancel_left₀ nz]
  have p (k : ℂ) := prodCoeff_eq_zero_of_ne I.property J.property hu hv hx hf
    (show k+(σ-k) ≠ α+β+γ-δ-2 by simpa using e)
  have q (k : ℂ) := iterCoeff_eq_zero_of_ne H.property G.property hu hv hx hf
    (show k+(σ-k) ≠ α+β+γ-δ-2 by simpa using e)
  simp [complete,p,q]

theorem weighted_test {a : ℂ} (nz : a ≠ 0) (h : Weighted a I J H G) (su : StronglyRational U)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW)
    (s : S.IsIrreducibleLW) (t : T.IsIrreducibleLW) (i : I ≠ 0) (j : J ≠ 0) :
    Test a⁻¹ I J H G := by
  obtain ⟨u,hu,v,hv,x,hx,f,hf,σ,z,lo,hi,live⟩ := product_live su p q r s t I J i j
  have e := weighted_exterior I J H G nz h u hu v hv x hx f hf σ z lo hi
  exact ⟨u,hu,v,hv,x,hx,f,hf,σ,z,lo,hi,e ▸ mul_ne_zero (inv_ne_zero nz) live,e⟩

#print axioms weighted_exterior
#print axioms weighted_test
end MonsterRoute.Reflection.Single.Series
end
