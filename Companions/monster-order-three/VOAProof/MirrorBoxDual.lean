import MirrorPointedTests

/-! An ordinary subgroup extension needs only the integral case
of the two-order comparison. No auxiliary lattice is needed here. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Channels Crossing Gluing
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {P : LWModule U}

theorem sector_dual (inc : P.carrier →ₗ[ℂ] B) (proj : B →ₗ[ℂ] P.carrier)
    (split : ∀ v, proj (inc v) = v) :
    Separates {f : B →ₗ[ℂ] ℂ | f.comp inc ∈ dual P} := by
  intro x y h
  have e : proj x = proj y := by
    apply Series.separates P
    intro f m
    exact h (f.comp proj) (by
      change (f.comp proj).comp inc ∈ dual P
      rwa [show (f.comp proj).comp inc = f from LinearMap.ext (fun v => by simp [split])])
  by_contra ne
  obtain ⟨f,m⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr ne)
  have a := h (f - (f.comp inc).comp proj) (by
    refine ⟨0,?_⟩
    intro _ _ v _
    simp [split])
  change f x - f (inc (proj x)) = f y - f (inc (proj y)) at a
  rw [e] at a
  rw [map_sub,sub_left_inj.mp a,sub_self] at m
  exact zero_ne_one m

theorem integral_matches {s t d : ℤ → ℂ}
    (h : Branch (transition 0 0) (transition 0 0) s t d) : Channels.Matches 0 s t d := by
  obtain ⟨_,_,_,i,j,f,a,b,c,e⟩ := h
  exact ⟨i,j,f,a,b,by simpa [transition] using c,by simpa [transition] using e⟩

variable {G : Type} [AddCommGroup G] {L : G → LWModule U}
    (D : OrdinaryArrows L) (Z : Cocycle G Phase)

theorem pointed_checks (su : StronglyRational U) (simple : ∀ i, (L i).IsIrreducibleLW)
    (h : PointedTests D Z) (x y z t : G) (e : x+(y+z)=t) (r : y+(x+z)=t) (l : (x+y)+z=t) :
    Checks (P := L x) (Q := L y) (R := L z) (S := L t) (T := L (y+z)) (M := L (x+z)) (N := L (x+y))
      (scalar (-Z.F x y z)) (scalar (-Z.O x y - Z.F y x z))
      (D.op x (y+z) t e).1 (D.op y z _ rfl).1 (D.op y (x+z) t r).1
      (D.op x z _ rfl).1 (D.op (x+y) z t l).1 (D.op x y _ rfl).1 := by
  have inv (a : Phase) : scalar (-a) = (scalar a)⁻¹ := by
    change (a.toMul⁻¹).val = _
    simp [scalar]
  rw [sub_eq_add_neg,scalar_add,inv (Z.F x y z),inv (Z.F y x z)]
  exact checks_of_exterior su (simple x) (simple y) (simple z) (simple t)
    (D.op _ _ _ r).property (D.op x z _ rfl).property (D.op _ _ _ l).property
    (D.op x y _ rfl).property (D.op y x _ (add_comm y x)).property _ _ _
    (h.skew x y _ rfl (add_comm y x))
    (weighted_exterior _ _ _ _ (scalar_ne _) (h.exterior x y z _ _ _ rfl rfl l e))
    (weighted_exterior _ _ _ _ (scalar_ne _) (h.exterior y x z _ _ _ (add_comm y x) rfl l r))

#print axioms pointed_checks
end MonsterRoute.Reflection.Single.Series
end
