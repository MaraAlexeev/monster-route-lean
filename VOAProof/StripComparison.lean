import StripProduct

/-! Two nonzero maps in opposite directions, on phases of coprime
orders, suffice. No label, injectivity, surjectivity or product condition
is imposed on either output. Both maps use the same neutral identification. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {R : VertexOperatorAlgebra C}
  {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}

def reversePair (X : Submodule ℂ (A × B)) : Submodule ℂ (B × A) :=
  X.comap ((LinearMap.snd ℂ B A).prod (LinearMap.fst ℂ B A))

theorem reverse_twice (X : Submodule ℂ (A × B)) : reversePair (reversePair X) = X := by
  ext ⟨x,y⟩
  rfl

theorem reverse_le {X Y : Submodule ℂ (A × B)} (h : X ≤ Y) : reversePair X ≤ reversePair Y :=
  fun _ m => h m

theorem reverse_join (X Y : Submodule ℂ (A × B)) :
    join W V (reversePair X) (reversePair Y) = reversePair (join V W X Y) := by
  have inc {D E : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
      (P : VertexOperatorAlgebra D) (Q : VertexOperatorAlgebra E) (S T : Submodule ℂ (D × E)) :
      join Q P (reversePair S) (reversePair T) ≤ reversePair (join P Q S T) :=
    bound Q P fun x hx y hy i => basic P Q (x := x.swap) (y := y.swap) hx hy i
  refine le_antisymm (inc V W X Y) ?_
  have t := reverse_le (inc W V (reversePair X) (reversePair Y))
  rwa [reverse_twice,reverse_twice,reverse_twice] at t

theorem Strip.reverse {U X} (s : Strip g z U a b X) :
    Strip z g (reversePair U) b a (reversePair X) := by
  obtain ⟨Y,eq⟩ := s.inv
  refine ⟨s.right_ne,s.left_ne,fun p hp => (s.phase p.swap hp).symm,
    ⟨?_,?_,?_⟩,reversePair Y,?_⟩
  · rw [reverse_join,s.based.unit]
  · rw [reverse_join,s.based.l]
  · rw [reverse_join,s.based.r]
  · rw [reverse_join,eq]

theorem some_phase (pos : 0 < n) (y : B) (ne : y ≠ 0) (z : Aut W) :
    ∃ b : ℂ, b ≠ 0 ∧ b^n = 1 ∧ avg z n b y ≠ 0 := by
  let a := Complex.exp (2 * Real.pi * Complex.I / n)
  have pr : IsPrimitiveRoot a n := Complex.isPrimitiveRoot_exp n pos.ne'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq : (∑ i ∈ Finset.range n, avg z n (a^i) y) = y := by
    simp only [avg_val,← Finset.smul_sum]
    rw [Finset.sum_comm,Finset.sum_eq_single 0]
    · simp [← Nat.cast_smul_eq_nsmul ℂ,nn,Aut.one_apply]
    · intro j hj ne
      have d := pr.pow_ne_one_of_pos_of_lt ne (Finset.mem_range.mp hj)
      have e : (a^j)⁻¹ ≠ 1 := inv_ne_one.mpr d
      have p (i : ℕ) : ((a^i)^j)⁻¹ = ((a^j)⁻¹)^i := by rw [inv_pow,← pow_mul,mul_comm,pow_mul]
      simp only [p,← Finset.sum_smul]
      rw [geom_sum_eq e,inv_pow,← pow_mul,mul_comm j n,pow_mul,pr.pow_eq_one,one_pow,inv_one,sub_self,zero_div,zero_smul]
    · simp [pos]
  by_contra! h
  apply ne
  rw [← eq]
  apply Finset.sum_eq_zero
  intro i _
  exact h _ (pow_ne_zero _ (pr.ne_zero pos.ne')) (by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow])

namespace FixedCopy
variable (I : FixedCopy R g) (J : FixedCopy R z)

def pairs : Submodule ℂ (A × B) := LinearMap.range (I.j.f.prod J.j.f)

theorem reverse_pairs : reversePair (J.pairs I) = I.pairs J := by
  ext ⟨x,y⟩
  change (∃ u, (J.j.f u,I.j.f u) = (y,x)) ↔ ∃ u, (I.j.f u,J.j.f u) = (x,y)
  simp [and_comm]

theorem neutral_val (per : g^n = 1) (pos : 0 < n) (u) :
    (I.neutral J per pos).f (I.j.f u) = J.j.f u := by
  have t : I.extract per (I.j.f u) = u := I.j.inj (by
    rw [I.extract_eq,avg_self pos one_ne_zero (fixed.mpr (I.fx u))])
  exact congrArg J.j.f t

theorem graph_pairs (per : g^n = 1) (pos : 0 < n) :
    (I.neutral J per pos).graph 1 = I.pairs J := by
  apply le_antisymm
  · rintro ⟨x,y⟩ h
    obtain ⟨m,e⟩ := (I.neutral J per pos).graph_mem.mp h
    obtain ⟨u,rfl⟩ := (I.range x).mp (fixed.mp m)
    exact ⟨u,Prod.ext rfl ((I.neutral_val J per pos u).symm.trans e)⟩
  · rintro _ ⟨u,rfl⟩
    exact (I.neutral J per pos).graph_mem.mpr ⟨fixed.mpr (I.fx u),I.neutral_val J per pos u⟩

/-- Only one source phase enters. The output can be anywhere in the target. -/
structure PartialMap (a : ℂ) where
  f : A →ₗ[ℂ] B
  acts : ∀ u i x, x ∈ part g a →
    f (V.smul (I.j.f u) i x) = W.smul (J.j.f u) i (f x)
  live : ∃ x ∈ part g a, f x ≠ 0

theorem PartialMap.strip_of_self (P : I.PartialMap J a) (vac : V.vacuum ≠ 0) (v : V.SelfDual) (w : StronglyRational W)
    (c : Cycle g z n) (nz : a ≠ 0) (ra : a^n = 1) :
    ∃ b X, Strip g z (I.pairs J) a b X := by
  obtain ⟨x,hx,ne⟩ := P.live
  obtain ⟨b,nb,rb,t⟩ := some_phase c.pos _ ne z
  let f := (avg z n b).comp (P.f.comp (avg g n a))
  suffices Nonempty (Transfer (I.neutral J c.per c.pos) a b) by
    obtain ⟨T⟩ := this
    exact ⟨b,T.graph,I.graph_pairs J c.per c.pos ▸ T.strip_of_self vac v w c nz nb ra rb⟩
  refine ⟨⟨f,?_,fun _ _ => avg_mem c.per' nb rb _,x,hx,?_⟩⟩
  · intro y hy i u
    obtain ⟨d,rfl⟩ := (I.range _).mp hy
    simp only [f,LinearMap.comp_apply,avg_act _ _ _ (I.fx d),
      P.acts _ _ _ (avg_mem c.per nz ra u),avg_act _ _ _ (J.fx d),I.neutral_val]
  · simpa only [f,LinearMap.comp_apply,avg_self c.pos nz hx] using t

theorem PartialMap.strip (P : I.PartialMap J a) (v : StronglyRational V) (w : StronglyRational W)
    (c : Cycle g z n) (nz : a ≠ 0) (ra : a^n = 1) :
    ∃ b X, Strip g z (I.pairs J) a b X :=
  P.strip_of_self I J v.toStronglyFinite.vacuum_ne_zero v.selfDual w c nz ra

theorem coprime_compare {m : ℕ} (cop : n.Coprime m) (pn : 0 < n) (pm : 0 < m)
    (pa : IsPrimitiveRoot a n) (pb : IsPrimitiveRoot b m)
    (v : StronglyRational V) (w : StronglyRational W)
    (pg : g^(n*m) = 1) (pz : z^(n*m) = 1)
    (P : I.PartialMap J a) (Q : J.PartialMap I b) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧ ∀ u, j.f (I.j.f u) = J.j.f u := by
  have pos : 0 < n*m := by positivity
  have c : Cycle g z (n*m) := ⟨pos,pg,pz,v.simple,w.simple⟩
  have r : Cycle z g (n*m) := ⟨pos,pz,pg,w.simple,v.simple⟩
  obtain ⟨d,X,x⟩ := P.strip I J v w c (pa.ne_zero pn.ne') (by rw [pow_mul,pa.pow_eq_one,one_pow])
  obtain ⟨e,Y,y⟩ := Q.strip J I w v r (pb.ne_zero pm.ne') (by rw [mul_comm n m,pow_mul,pb.pow_eq_one,one_pow])
  have u : Anchor g z (I.pairs J) := I.graph_pairs J pg pos ▸ (I.neutral J pg pos).anchor
  have t : Anchor z g (J.pairs I) := J.graph_pairs I pz pos ▸ (J.neutral I pz pos).anchor
  have pe := y.primitive t r pb
  have pr : IsPrimitiveRoot (a*e) (n*m) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [(Commute.all a e).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rwa [← pa.eq_orderOf,← pe.eq_orderOf]),← pa.eq_orderOf,← pe.eq_orderOf]
  have rev := y.reverse
  rw [I.reverse_pairs] at rev
  obtain ⟨j,bij,eq⟩ := (x.mul rev).identify u c pr
  exact ⟨j,bij,fun d => eq _ _ ⟨d,rfl⟩⟩
end FixedCopy
#print axioms FixedCopy.coprime_compare
end MonsterRoute.Products
