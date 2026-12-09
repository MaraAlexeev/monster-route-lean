import MirrorFourSigns

/-! An ordinary copy fixes the diagonal sign on its support.
Take the last nonzero mode of a vector against itself. Ordinary skew
forces an even power there. The positive half-turn on the corresponding
one-dimensional intertwiner space therefore has eigenvalue one. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.VertexOperatorAlgebra VOA.SkewIntertwiner VOA.Huang VOA.Huang.BraidingSkew
open Canonical.Subdivision Gluing
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P N : LWModule U}

theorem self_sign (I J : Op P P N) (line : Spans I)
    {d : ℂ} (test : SwapTest d J J) (line' : Spans J)
    (u : P.carrier) (m : ℂ) (nz : I.1 m u u ≠ 0)
    (last : ∀ k : ℕ, k ≠ 0 → I.1 (m+k) u u = 0) : d = omegaPhase m := by
  obtain ⟨a,rfl⟩ := line J
  have h := swap_of_test line' test
  have live : a ≠ 0 := by
    obtain ⟨k,v,w,n,_⟩ := test
    intro e
    subst a
    rw [zero_smul] at n
    exact n rfl
  have e := congrArg (fun Y => Y m u u) h
  rw [skewModes_apply (trunc_of_isIntertwining (a • I).property),sSum,
    finsum_eq_single _ (0:ℕ)] at e
  · have z := smul_ne_zero live nz
    apply smul_left_injective ℂ z
    simpa [sTerm,sc] using e.symm
  intro k h
  simp [sTerm,last k h]

theorem integer_phase (k : ℤ) : omegaPhase (k:ℂ) = sgn (-k-1) := by
  have e : ∀ t : ℤ, sgn (t-1) = -sgn t := by
    intro t
    have h := sgn_succ (t-1)
    rw [sub_add_cancel] at h
    rw [h,neg_neg]
  refine Int.inductionOn' k (-1) (by norm_num [sgn,omegaPhase]) ?_ ?_
  · intro i _ ih
    rw [show -(i+1)-1 = (-i-1)-1 by ring,e,Int.cast_add,Int.cast_one,omegaPhase_succ,ih]
  intro i _ ih
  have h := omegaPhase_succ ((i:ℂ)-1)
  rw [sub_add_cancel] at h
  rw [show -(i-1)-1 = (-i-1)+1 by ring,sgn_succ,Int.cast_sub,Int.cast_one,← ih,h,neg_neg]

theorem ordinary_sign (u : A) (k : ℤ) (nz : U.smul u k u ≠ 0)
    (last : ∀ l : ℤ, k < l → U.smul u l u = 0) : omegaPhase (k:ℂ) = 1 := by
  have e := U.skew_mode u u k
  rw [finsum_eq_single _ (0:ℕ)] at e
  · rw [integer_phase]
    apply smul_left_injective ℂ nz
    simpa using! e.symm
  intro j n
  have z : U.Y u (-k-1-j) u = 0 := by
    have t := last (k+j) (by omega)
    change U.Y u (-(k+j)-1) u = 0 at t
    rwa [show -k-1-j=-(k+j)-1 by ring]
  rw [z,map_zero,smul_zero,smul_zero]

variable {n : ℕ} [NeZero n] {B X : Obj} {L : Label n → LWModule B.V}
    {S : AddSubgroup (Label n)}

theorem axis_sign (copy : Canonical.Subdivision.Copy B X L S) (simple : X.V.IsSimple)
    (dim : Dimensions (U := B) L) (i : Label n) (m : i ∈ S)
    (J : Op (L i) (L i) (L (i+i))) (live : J ≠ 0)
    {d : ℂ} (test : SwapTest d J J) : d = 1 := by
  classical
  let D := copy.plain simple
  let w : S := ⟨i,m⟩
  obtain ⟨I,ne,read⟩ := D.operator w w
  obtain ⟨u,nu⟩ := D.live w
  obtain ⟨a,t⟩ := X.V.toPreVertexAlgebra.smul_eventually_zero (D.put w u) (D.put w u)
  obtain ⟨k,nz,top⟩ := Int.exists_greatest_of_bdd
    (P := fun k => X.V.smul (D.put w u) k (D.put w u) ≠ 0)
    ⟨a+1,fun k h => le_of_not_gt (fun e => h (t k (by omega)))⟩
    (Products.live_pair simple nu nu)
  have last (l : ℤ) (h : k < l) : X.V.smul (D.put w u) l (D.put w u) = 0 :=
    Classical.byContradiction fun z => (not_le.mpr h) (top l z)
  have lines := lines_of_dimensions dim
  refine (self_sign (P := L i) (N := L (i+i)) I J (grid_spans lines i i I ne) test
    (grid_spans lines i i J live) u (k:ℂ) ?_ ?_).trans (ordinary_sign _ _ nz last)
  · intro z
    exact nz ((read k u u).symm.trans ((congrArg (D.put (w+w)) z).trans (map_zero _)))
  intro j h
  apply D.inj (w+w)
  rw [← Int.cast_natCast j,← Int.cast_add,map_zero]
  exact (read (k+j) u u).trans (last _ (by omega))

#print axioms axis_sign
end MonsterRoute.Reflection.Single.Series
end
