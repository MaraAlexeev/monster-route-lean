import MirrorCompare

/-! Six genuine tensor arrows, three orders of multiplication.
The prescribed two scalar comparisons in each separate theory
suffice. There is no comparison hypothesis on tensor products. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Channels Crossing VOA.Huang.MatrixCoeff
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

private theorem multiply_conv (a b : ℂ) (s t : ℤ → ℂ) (i : ℤ) :
    (a*b) * conv s t i = conv (fun j => a*s j) (fun j => b*t j) i := by
  rw [conv,conv,mul_finsum]
  exact finsum_congr fun _ => by ring

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    {P Q R S T M N : LWModule U} {X Y Z W D E F : LWModule V}

theorem six (c : C2Cofinite U) (d : C2Cofinite V)
    (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW) (r : R.IsIrreducibleLW) (s : S.IsIrreducibleLW)
    (x : X.IsIrreducibleLW) (y : Y.IsIrreducibleLW) (z : Z.IsIrreducibleLW) (w : W.IsIrreducibleLW)
    (I : Edge P T S X D W) (J : Edge Q R T Y Z D)
    (K : Edge Q M S Y E W) (L : Edge P R M X Z E)
    (H : Edge N R S F Z W) (G : Edge P Q N X Y F)
    {u : P.carrier} {v : Q.carrier} {t : R.carrier} {α β γ δ : ℂ}
    (hu : u ∈ P.isMod.weight α) (hv : v ∈ Q.isMod.weight β) (ht : t ∈ R.isMod.weight γ)
    {b : X.carrier} {e : Y.carrier} {m : Z.carrier} {α' β' γ' : ℂ}
    (hb : b ∈ X.isMod.weight α') (he : e ∈ Y.isMod.weight β') (hm : m ∈ Z.isMod.weight γ')
    (f : S.carrier →ₗ[ℂ] ℂ) (hf : SupportedAt S.isMod f δ) (g : W.carrier →ₗ[ℂ] ℂ)
    (a o a' o' : ℂ) (n : ℤ)
    (h : Compare a o (prodCoeff I.I J.I f u v t) (prodCoeff K.I L.I f v u t)
      (iterCoeff H.I G.I f u v t) (α+β+γ-δ-2))
    (h' : Compare a' o' (prodCoeff I.J J.J g b e m) (prodCoeff K.J L.J g e b m)
      (iterCoeff H.J G.J g b e m) ((n:ℂ)-2-(α+β+γ-δ-2))) :
    FromFactors
      (fun i => (a*a') * pair f g (I.field.atPower i (u ⊗ₜ[ℂ] b)
        (J.field.atPower (-n-i-2) (v ⊗ₜ[ℂ] e) (t ⊗ₜ[ℂ] m))))
      (fun i => (o*o') * pair f g (K.field.atPower (-n-i-2) (v ⊗ₜ[ℂ] e)
        (L.field.atPower i (u ⊗ₜ[ℂ] b) (t ⊗ₜ[ℂ] m))))
      (fun i => pair f g (H.field.atPower (-n-i-2)
        (G.field.atPower i (u ⊗ₜ[ℂ] b) (v ⊗ₜ[ℂ] e)) (t ⊗ₜ[ℂ] m))) := by
  let σ := α+β+γ-δ-2
  let τ := (n:ℂ)-2-σ
  have l := from_comparison c p q r s I.first J.first K.first L.first H.first G.first
    I.shift L.shift G.shift hu hv ht h
  have k := from_comparison d x y z w I.second J.second K.second L.second H.second G.second
    I.other L.other G.other hb he hm h'
  have sum (i : ℤ) : σ+τ = -(i:ℂ)-((-n-i-2:ℤ):ℂ)-4 := by
    unfold τ
    push_cast
    ring
  have rev (i : ℤ) : σ+τ = -((-n-i-2:ℤ):ℂ)-i-4 := by rw [sum i];ring
  have direct (i : ℤ) := (I.read_product J u v t b e m f g σ τ i (-n-i-2) (sum i)
    (fun _ _ ne => prodCoeff_eq_zero_of_ne I.first J.first hu hv ht hf ne)).1
  have back (i : ℤ) := (K.read_product L v u t e b m f g σ τ (-n-i-2) i (rev i)
    (fun _ _ ne => prodCoeff_eq_zero_of_ne K.first L.first hv hu ht hf
      (by rw [add_comm β α];exact ne))).2
  have last (i : ℤ) := H.read_iterate G u v t b e m f g σ τ (-n-i-2) i (rev i)
    (fun _ _ ne => iterCoeff_eq_zero_of_ne H.first G.first hu hv ht hf ne)
  convert complementary l k using 1
  · exact funext fun i => (congrArg ((a*a') * ·) (direct i)).trans (multiply_conv _ _ _ _ _)
  · exact funext fun i => (congrArg ((o*o') * ·) (back i)).trans (multiply_conv _ _ _ _ _)
  · exact funext last

#print axioms six
end MonsterRoute.Reflection.Single.Series
end
