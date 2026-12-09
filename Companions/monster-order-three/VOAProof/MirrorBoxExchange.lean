import MirrorBoxDual

/-! For any realization by summands of an integral table, the ordered
matrix comparisons imply the projective exchange law. Its exponent
depends only on the two inserted vectors, uniformly in the third. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Channels Crossing Gluing VOA.Huang.MatrixCoeff
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {G : Type} [AddCommGroup G] {L : G → LWModule U}
    (D : OrdinaryArrows L) (Z : Cocycle G Phase) (su : StronglyRational U)
    (simple : ∀ i, (L i).IsIrreducibleLW) (h : PointedTests D Z)
    (off : ∀ i j t, i+j=t → Offset (L i) (L j) (L t) 0)
    (inc : ∀ i, (L i).carrier →ₗ[ℂ] B) (proj : ∀ i, B →ₗ[ℂ] (L i).carrier)
    (split : ∀ i v, proj i (inc i v) = v)
    (Y : B →ₗ[ℂ] FormalDist (End ℂ B))
    (act : ∀ i j t e u v k, modes Y (inc i u) k (inc j v) = inc t ((D.op i j t e).1 k u v))

private theorem spans_image (P : LWModule U) (f : P.carrier →ₗ[ℂ] B) (v : P.carrier) :
    f v ∈ Submodule.span ℂ (f '' vectors P) := by
  rw [← Submodule.map_span,Series.span]
  exact ⟨v,Submodule.mem_top,rfl⟩

include su simple h off split act
theorem sector_duality (i j k : G) (u : (L i).carrier) (v : (L j).carrier) (w : (L k).carrier) :
    Duality (modes Y) (modes Y) (inc i u) (inc j v) (inc k w)
      (scalar (-Z.F i j k)) (scalar (-Z.O i j - Z.F j i k)) := by
  let t := i+(j+k)
  have e : i+(j+k)=t := rfl
  have r : j+(i+k)=t := add_left_comm j i k
  have l : (i+j)+k=t := add_assoc i j k
  refine of_span _ _ _ _ (sector_dual (P := L t) (inc t) (proj t) (split t)) ?_
    (spans_image (L i) (inc i) u) (spans_image (L j) (inc j) v) (spans_image (L k) (inc k) w)
  rintro _ ⟨x,⟨α,hx⟩,rfl⟩ _ ⟨y,⟨β,hy⟩,rfl⟩ _ ⟨z,⟨γ,hz⟩,rfl⟩ f hf m
  have c := pointed_checks D Z su simple h i j k t e r l x ⟨α,hx⟩ y ⟨β,hy⟩ z ⟨γ,hz⟩
    (f.comp (inc t)) hf (m:ℂ)
  have b := integral_matches (from_comparison su.c2Cofinite (simple i) (simple j) (simple k) (simple t)
    (D.op _ _ _ e).property (D.op j k _ rfl).property (D.op _ _ _ r).property
    (D.op i k _ rfl).property (D.op _ _ _ l).property (D.op i j _ rfl).property
    (off _ _ _ e) (off i k _ rfl) (off i j _ rfl) hx hy hz c)
  unfold outer Channels.inner iter
  simp only [act j k _ rfl, act i k _ rfl, act i j _ rfl, act _ _ _ e, act _ _ _ r, act _ _ _ l]
  unfold Edge.series Edge.reverse at b
  simpa only [Int.cast_natCast,Nat.cast_one,prodCoeff,iterCoeff,LinearMap.comp_apply,
    Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_zero,Int.cast_neg,
    sub_zero,mul_one,show ∀ a : ℂ, 0-(a+1)=0-a-1 from fun a => by ring,
    show ∀ a b : ℂ, a+(b+1)=a-(0-b-1) from fun a b => by ring,
    show ∀ b : ℂ, -1-b=0-b-1 from fun b => by ring,
    show ∀ a b : ℂ, a+b+1=a-(0-b-1) from fun a b => by ring] using b

theorem sector_exchange (cut : Truncated (modes Y)) (i j : G) (u : (L i).carrier) (v : (L j).carrier) :
    ∃ N : ℕ, ∀ k w, mulBySubPow N
      (defect Y (scalar (exchange Z i j k)) (inc i u) (inc j v) (inc k w)) = 0 := by
  obtain ⟨m,b⟩ := cut (inc i u) (inc j v)
  refine ⟨m.toNat,fun k w => local_at Y cut (scalar_ne _) ?_
    (sector_duality D Z su simple h off inc proj split Y act i j k u v w) _ (fun a ha => b a (by omega))⟩
  rw [← scalar_add]
  unfold exchange
  congr 1
  abel

#print axioms sector_exchange
end MonsterRoute.Reflection.Single.Series
end
