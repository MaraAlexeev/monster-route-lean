import MirrorHuangMaps

/-! Transport comparisons along a separate ordinary module
isomorphism at each label. In particular the lattice translates
can use convenient integral representatives even across a carry. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA VOA.Huang VOA.Huang.FusionUnit VOA.Huang.FusionProduct VOA.Huang.TensorCat CategoryTheory
open VOA.SkewIntertwiner VOA.Huang.BraidingSkew VOA.Huang.MatrixCoeff
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 17000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N P' Q' R' S' T' N' : LWModule U}

abbrev Equ (P Q : LWModule U) := ModuleEquiv U P.isMod Q.isMod
def ident (P : LWModule U) : Equ P P := ⟨LinearEquiv.refl ℂ _,fun _ _ _ => rfl⟩

variable (p : Equ P P') (q : Equ Q Q') (r : Equ R R')
    (s : Equ S S') (t : Equ T T') (n : Equ N N')

abbrev forward : obj P ⟶ obj P' := ⟨p.toLinearEquiv.toLinearMap,p.map_act⟩

def back (I : Op P' Q' N') : Op P Q N :=
  postcompose (restrictInputs (forward p) (forward q) I) N.isMod (forward n.symm)

theorem back_read (I : Op P' Q' N') (k u v) :
    n.toLinearEquiv ((back p q n I).1 k u v) = I.1 k (p.toLinearEquiv u) (q.toLinearEquiv v) :=
  n.toLinearEquiv.apply_symm_apply _

theorem back_live (I : Op P' Q' N') (h : I ≠ 0) : back p q n I ≠ 0 := by
  intro e
  apply h
  refine Subtype.ext (funext fun k => LinearMap.ext fun u => LinearMap.ext fun v => ?_)
  obtain ⟨x,rfl⟩ := p.toLinearEquiv.surjective u
  obtain ⟨y,rfl⟩ := q.toLinearEquiv.surjective v
  rw [← back_read p q n,e]
  exact map_zero _

theorem back_swap (I : Op P' Q' N') (J : Op Q' P' N') (j : J ≠ 0) (a : ℂ)
    (h : (skew (obj P') (obj Q') (obj N') I).1 = a • J.1) :
    SwapTest a (back p q n I) (back q p n J) := by
  have e : skew (obj P) (obj Q) (obj N) (back p q n I) = a • back q p n J := by
    have b : skew (obj P') (obj Q') (obj N') I = a • J := Subtype.ext h
    have x := skew_postcompose (restrictInputs (forward p) (forward q) I) (forward n.symm)
    have y := skew_restrictInputs (Z := obj N') I (forward p) (forward q)
    have z := y.trans (congrArg (restrictInputs (forward q) (forward p)) b)
    rw [map_smul] at z
    refine x.trans ((congrArg (fun K => postcompose K N.isMod (forward n.symm)) z).trans ?_)
    refine Subtype.ext (funext fun k => LinearMap.ext fun v => LinearMap.ext fun u => ?_)
    exact map_smul n.symm.toLinearEquiv a _
  have w : ∃ m v u, (back q p n J).1 m v u ≠ 0 := by
    by_contra! z
    exact back_live q p n J j (Subtype.ext (funext fun m =>
      LinearMap.ext fun v => LinearMap.ext fun u => z m v u))
  obtain ⟨m,v,u,z⟩ := w
  exact ⟨m,v,u,z,congrArg (fun K : Op Q P N => K.1 m v u) e⟩

theorem moves_weight {α : ℂ} {x : P.carrier} (hx : x ∈ P.isMod.weight α) :
    p.toLinearEquiv x ∈ P'.isMod.weight α :=
  hom_mem_weight (A₂ := P.isMod) (A₃ := P'.isMod) (forward p).property hx

theorem back_value (I : Op P' T' S') (J : Op Q' R' T') (H : Op N' R' S') (G : Op P' Q' N')
    (a : ℂ) (h : Weighted a I J H G) :
    Weighted a (back p t s I) (back q r t J) (back n r s H) (back p q n G) := by
  intro α β γ δ u v x f hu hv hx hf z lo hi
  let g := f.comp s.symm.toLinearEquiv.toLinearMap
  have hg : SupportedAt S'.isMod g δ := fun _ ne _ hy => hf _ ne _ (moves_weight s.symm hy)
  have c := h α β γ δ _ _ _ g (moves_weight p hu) (moves_weight q hv) (moves_weight r hx) hg z lo hi
  have eval (y : S.carrier) : f y = g (s.toLinearEquiv y) := congrArg f (s.toLinearEquiv.symm_apply_apply y).symm
  refine Eq.trans ?_ (Eq.trans c ?_)
  · refine tsum_congr fun w => ?_
    rw [eval,back_read,back_read]
  congr 1
  refine tsum_congr fun w => ?_
  rw [eval,back_read,back_read]

#print axioms back_swap
#print axioms back_value
end MonsterRoute.Reflection.Single.Series.Native
end
