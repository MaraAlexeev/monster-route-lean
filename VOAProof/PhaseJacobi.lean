import PhaseResidue

/-! Extend the coefficient equality from homogeneous vectors to the
whole of each simple module. -/
noncomputable section
namespace MonsterRoute.Channels.Arrow
open VOA Module
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B X Z P M U : LWModule W}
    {I : Arrow A B P} {J : Arrow P X Z} {K : Arrow B X M} {L : Arrow A M Z}
    {S : Arrow A X U} {T : Arrow B U Z}
    {u : A.carrier} {v : B.carrier} {x : X.carrier}
    {p q : ℂ} {l : ℤ}

private theorem plus {u' u'' : A.carrier} {v' v'' : B.carrier} {x' x'' : X.carrier}
    (h : Jacobi I J K L S T u' v' x' p q l) (g : Jacobi I J K L S T u'' v'' x'' p q l)
    (a : ∀ n, front K L u v x p q l n =
      front K L u' v' x' p q l n + front K L u'' v'' x'' p q l n)
    (b : ∀ n, front S T v u x q p l n =
      front S T v' u' x' q p l n + front S T v'' u'' x'' q p l n)
    (d : ∀ n, rear I J u v x p q l n =
      rear I J u' v' x' p q l n + rear I J u'' v'' x'' p q l n) :
    Jacobi I J K L S T u v x p q l := by
  unfold Jacobi at *
  simp_rw [a,b,d]
  rw [finsum_add_distrib (front_fin ..) (front_fin ..),
    finsum_add_distrib (front_fin ..) (front_fin ..),
    finsum_add_distrib (rear_fin ..) (rear_fin ..),← h,← g,smul_add]
  abel

private theorem weights (A : LWModule W) {motive : A.carrier → Prop} (y : A.carrier)
    (add : ∀ x z, motive x → motive z → motive (x+z))
    (hom : ∀ α, ∀ x ∈ A.isMod.weight α, motive x) : motive y := by
  have t : y ∈ ⨆ α, A.isMod.weight α := by
    rw [A.isMod.isInternal.submodule_iSup_eq_top];exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive:=motive) t hom (hom 0 _ (zero_mem _)) add

theorem jacobi (c : C2Cofinite W)
    (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
    (r : X.IsIrreducibleLW) (z : Z.IsIrreducibleLW)
    {R : Arrow B A P} (h : Associates I J K L) (g : Associates R J S T)
    (sk : Skew (A:=A) (B:=B) (P:=P) I.val R.val)
    (o : On L p) (t : On T q) (i : On I 0) (j : On R 0)
    (u : A.carrier) (v : B.carrier) (x : X.carrier) (l : ℤ) :
    Jacobi I J K L S T u v x p q l := by
  refine weights A (motive:=fun u => Jacobi I J K L S T u v x p q l) u ?_ (fun _ u hu => ?_)
  · intro _ _ e f
    apply plus e f <;> intro n <;> simp only [front,rear,map_add,LinearMap.add_apply,smul_add]
  refine weights B (motive:=fun v => Jacobi I J K L S T u v x p q l) v ?_ (fun _ v hv => ?_)
  · intro _ _ e f
    apply plus e f <;> intro n <;> simp only [front,rear,map_add,LinearMap.add_apply,smul_add]
  refine weights X (motive:=fun x => Jacobi I J K L S T u v x p q l) x ?_ (fun _ x hx => ?_)
  · intro _ _ e f
    apply plus e f <;> intro n <;> simp only [front,rear,map_add,smul_add]
  exact homogeneous l c a b r z h g sk o t i j hu hv hx

#print axioms jacobi
end MonsterRoute.Channels.Arrow
