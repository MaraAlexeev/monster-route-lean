import MirrorCompleteTables

/-! Reflection from the ordinary coherence packages of the base and
rank-one lattice. There are no further scalar or sign assumptions. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA VOA.Huang.TensorCat Channels Canonical.Subdivision Gluing
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X Y : Obj} {L : Label n → LWModule U.V}

theorem read_swap {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {G : Type} [AddCommGroup G] {M : G → LWModule V} {D : OrdinaryArrows M}
    {P : Cocycle G Gluing.Phase} (p : PointedTests D P) (i j t : G) (a : i+j=t) (b : j+i=t) :
    SwapTest (swapPhase P i j) (D.op i j t a) (D.op j i t b) := by
  have w : ∃ m v u, (D.op j i t b).1 m v u ≠ 0 := by
    by_contra! z
    exact D.live j i t b (Subtype.ext (funext fun m =>
      LinearMap.ext fun v => LinearMap.ext fun u => z m v u))
  obtain ⟨m,v,u,z⟩ := w
  refine ⟨m,v,u,z,?_⟩
  rw [p.skew i j t a b]
  rfl

variable {D : OrdinaryArrows L} {C : OrdinaryArrows (Cycle n)}
    {P : Cocycle (Label n) Gluing.Phase} {Q : Cocycle (ZMod (2*n)) Gluing.Phase}
    (p : PointedTests D P) (q : PointedTests C Q)
include p q

theorem primitive : Primitive (U := U) L P Q := by
  constructor
  · exact fun i _ => ⟨_,D.live i i _ rfl,read_swap p i i _ rfl rfl⟩
  · have a : ((1,0):Label n)+(0,1) = (1,1) := by simp
    have b : ((0,1):Label n)+(1,0) = (1,1) := by simp
    exact ⟨_,_,D.live _ _ _ a,D.live _ _ _ b,read_swap p _ _ _ a b,read_swap p _ _ _ b a⟩
  have s : Equ (lattice n 1) (Cycle n 1) := by simpa using (representative (n := n) 1)
  have t : Equ (lattice n (1+1)) (Cycle n (1+1)) := by
    simpa only [Int.cast_add,Int.cast_one] using (representative (n := n) (1+1))
  exact ⟨_,back_live s s t _ (C.live 1 1 _ rfl),back_swap s s t _ _ (C.live 1 1 _ rfl) _
    (q.skew 1 1 _ rfl rfl)⟩

theorem coherent (su : StronglyRational U.V) (grid : SplitFusion (U := U) L)
    (r : Residues (U := U) L) : Coherent (U := U) L := by
  let b := listChoice D (rowPlacement (U := U) (L := L))
  let c := listChoice C (latPlacement n)
  let T : Normalized (U := U) L :=
    ⟨_,_,units b c,paired_neutral r b c 0,paired_neutral r b c 1,paired_right r b c,
      paired_live r b c 0,paired_live r b c 1⟩
  have values (t : ℤ) : ValueTests (paired r b c 0) (paired r b c t) P Q := by
    intro i j k m z e f l
    exact ⟨list_value D rowPlacement p su (fun _ _ => grid.simple _) t i j k m z e f l,
      list_value C (latPlacement n) q (VOA.Classification.COne.V2m_stronglyRational n (NeZero.pos n))
        (fun _ _ => lattice_simple _ _) t i j k m z e f l⟩
  exact ⟨T,P,Q,primitive p q,
    fun i j => ⟨list_swap D rowPlacement p i j,list_swap C (latPlacement n) q i j⟩,
    values 0,values 1⟩

omit p q in
theorem from_huang (src : Canonical.Subdivision.Copy U X L (H n n))
    (dst : Canonical.Subdivision.Copy U Y L (H n 1))
    (sx : X.V.IsSimple) (sy : Y.V.IsSimple) (r : Residues (U := U) L)
    (dim : Dimensions (U := U) L) (su : StronglyRational U.V)
    (grid : SplitFusion (U := U) L) (pos : ∀ x, (L x).h.re ≤ 0 → x = 0)
    {F : FusionChoice U.V} {K : FusionChoice (rankOne n)} (base : Data F) (lat : Data K) :
    OneCoset (U := U) L := by
  obtain ⟨_,_,bp⟩ := ordinary_base src su base grid dim
  obtain ⟨_,_,lp⟩ := ordinary_lattice lat
  exact (coherent bp lp su grid r).one_coset src dst sx sy r dim su grid pos

#print axioms primitive
#print axioms coherent
#print axioms from_huang
end MonsterRoute.Reflection.Single.Series.Native
end
