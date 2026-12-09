import PrimeUnified

/-! Read the entire source from its primitive phase. The only supplied
source map is the ordinary embedding of label (0,1). -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Products.Clifford Fractional Fractional.Column Module
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

structure OldRead (I : FixedCopy U.V g) (L : Label n → LWModule U.V)
    (j : ZMod n) (x : Label n) where
  f : (L x).carrier →ₗ[ℂ] X.A
  inj : Function.Injective f
  act : Channels.Respects (L x).isMod (Products.Clifford.restrict I.j (adjointModule X.V)) f
  range : LinearMap.range f = Products.part g (Fractional.root n ^ j.val)

private theorem all_live (hx : Good X) (per : g^n = 1)
    (live : Products.part g (Fractional.root n) ≠ ⊥) (j : ZMod n) :
    Products.part g (Fractional.root n ^ j.val) ≠ ⊥ := by
  have pos := NeZero.pos n
  have pr := primitive pos
  have root := pr.ne_zero pos.ne'
  obtain ⟨x,h,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  suffices ∀ k ≤ n, Products.part g (Fractional.root n ^ (n-k)) ≠ ⊥ by
    simpa [Nat.sub_sub_self j.val_lt.le] using this (n-j.val) (Nat.sub_le ..)
  intro k
  induction k with
  | zero =>
    intro _ e
    rw [Nat.sub_zero,pr.pow_eq_one] at e
    exact hx.1 (e.le (fixed.mpr g.map_vacuum))
  | succ k ih =>
    intro le no
    apply ih (by omega)
    apply eq_bot_iff.mpr
    have r : (Fractional.root n ^ (n-k.succ)) ^ n = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]
    rw [show n-k = n-k.succ+1 by omega,pow_succ]
    apply phase_span hx.2.1.simple pos per (pow_ne_zero _ root) root r h nx
    intro u hu m
    rw [show u = 0 from no.le hu,X.V.smul_zero_left]
    exact zero_mem _

private theorem read_old (hx : Good X) (per : g^n = 1)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x))
    (j : ZMod n) (live : Products.part g (Fractional.root n ^ j.val) ≠ ⊥) :
    ∃ x, Nonempty (OldRead I L j x) := by
  let S := Products.part g (Fractional.root n ^ j.val)
  have h := simple_phase (J:=I) hx (NeZero.pos n) per
    (pow_ne_zero _ ((primitive (NeZero.pos n)).ne_zero (NeZero.ne n))) live
  let Q := Products.Clifford.restrict I.j (adjointModule X.V)
  let T : WeakModule.Submodule' Q.toWeakModule := ⟨S,h.2.1⟩
  let M := Q.submodule T
  have ir : M.IsIrreducible := by
    refine ⟨Submodule.nontrivial_iff_ne_bot.mpr live,fun R => or_iff_not_imp_left.mpr fun nz => top_unique ?_⟩
    obtain ⟨x,m,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    intro y _
    obtain ⟨z,m,e⟩ := h.2.2 x.val x.property (fun z => nx (Subtype.ext z))
      (R.carrier.map S.subtype) (fun u k => ⟨_,R.act_mem u k m,rfl⟩) y.property
    exact (show z = y from Subtype.ext e) ▸ m
  obtain ⟨w,low,m⟩ := M.exists_isLowestWeight_of_irreducible ir
  let B : LWModule U.V := { carrier := S, isMod := M, h := w, isLow := low, realized := m }
  obtain ⟨x,⟨e⟩⟩ := full B ir
  let a := e.symm.toLinearEquiv
  refine ⟨x,⟨⟨S.subtype.comp a.toLinearMap,S.subtype_injective.comp a.injective,
    fun u k v => congrArg S.subtype (e.symm.intertwine_mode u k v),?_⟩⟩⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,rfl⟩
    exact (a v).property
  · intro x m
    obtain ⟨v,e⟩ := a.surjective (⟨x,m⟩ : S)
    exact ⟨v,congrArg S.subtype e⟩

private theorem old_action (hx : Good X) (per : g^n = 1)
    (A : OldRead I L 1 (0,1))
    {j x y} (B : OldRead I L j x) (C : OldRead I L (1+j) y) :
    ∃ J : ↥(intertwiningSpace (L (0,1)).isMod (L x).isMod (L y).isMod), J ≠ 0 := by
  have pos := NeZero.pos n
  have pr := primitive pos
  have nz := pr.ne_zero pos.ne'
  obtain ⟨J,eq⟩ := Channels.restrict_arrow (ordinary_action I.j (adjointModule X.V))
    A.act B.act C.act C.inj (by
      intro q u v
      by_cases h : ∃ k : ℤ, (k:ℂ) = q
      · obtain ⟨k,rfl⟩ := h
        rw [moduleModes_apply_intCast,C.range,Line.add_label pr]
        exact multiply (A.range.le ⟨u,rfl⟩) (B.range.le ⟨v,rfl⟩) k
      rw [moduleModes_of_not_int _ (not_exists.mp h)]
      exact zero_mem _)
  refine ⟨J,?_⟩
  intro no
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  obtain ⟨w,_,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L y).realized
  have ne : B.f v ≠ 0 := fun z => nv (B.inj (z.trans (map_zero _).symm))
  have root : (Fractional.root n ^ (1 : ZMod n).val)^n = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]
  have h := phase_span hx.2.1.simple pos per (pow_ne_zero _ nz) (pow_ne_zero _ nz)
    root (B.range.le ⟨v,rfl⟩) ne ⊥ (by
      intro u hu k
      obtain ⟨a,rfl⟩ := A.range.ge hu
      have t := eq k a v
      rw [moduleModes_apply_intCast,no] at t
      exact t.symm.trans (map_zero _))
  rw [← Line.add_label pr] at h
  exact nw (C.inj ((show C.f w = 0 from h (C.range.le ⟨w,rfl⟩)).trans (map_zero _).symm))


structure Generator (I : FixedCopy U.V g) (L : Label n → LWModule U.V) where
  f : (L (0,1)).carrier →ₗ[ℂ] X.A
  inj : Function.Injective f
  act : ∀ u k v, f (mode ((L (0,1)).isMod.YM u) k v) = X.V.smul (I.j.f u) k (f v)
  phase : ∀ v, g (f v) = Fractional.root n • f v

theorem Generator.all (A : Generator I L) (hx : Good X) (per : g^n = 1) (hn : 1 < n)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x))
    (support : GeneratorSupport U L) :
    ∀ j, Nonempty (OldRead I L j (0,j)) := by
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L (0,1)).realized
  have ne : A.f v ≠ 0 := fun z => nv (A.inj (z.trans (map_zero _).symm))
  have m := Products.mem.mpr (A.phase v)
  have live : Products.part g (Fractional.root n) ≠ ⊥ := fun e => ne (e.le m)
  have eq : LinearMap.range A.f = Products.part g (Fractional.root n) := by
    refine le_antisymm ?_ ((simple_phase (J:=I) hx (NeZero.pos n) per
      ((primitive (NeZero.pos n)).ne_zero (NeZero.ne n)) live).2.2 _ m ne _ ?_)
    · rintro _ ⟨u,rfl⟩
      exact Products.mem.mpr (A.phase u)
    exact fun u k => ⟨_,A.act u k v⟩
  have one : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt hn
  let B : OldRead I L 1 (0,1) := ⟨A.f,A.inj,A.act,by rw [one,pow_one,eq]⟩
  have induct (k : ℕ) : Nonempty (OldRead I L (1+k) (0,1+k)) := by
    induction k with
    | zero => simpa using (show Nonempty (OldRead I L 1 (0,1)) from ⟨B⟩)
    | succ k ih =>
      obtain ⟨C⟩ := ih
      obtain ⟨y,⟨E⟩⟩ := read_old (I:=I) hx per full (1+(1+k)) (all_live hx per live _)
      obtain ⟨J,nz⟩ := old_action hx per B C E
      have t : y = (0,1+(1+(k:ZMod n))) := by rw [support _ _ J nz];exact Prod.ext (zero_add _) rfl
      subst y
      rw [Nat.cast_succ,add_comm (k:ZMod n)]
      exact ⟨E⟩
  intro j
  simpa using induct (j-1).val

theorem Generator.source (A : Generator I L) (hx : Good X) (per : g^n = 1) (hn : 1 < n)
    (simple : ∀ x, (L x).isMod.IsIrreducible)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x))
    (support : GeneratorSupport U L) : Nonempty (SourceCover I L) := by
  have h (i : H n n) : Nonempty (OldRead I L i.val.2 i.val) := by
    have t : i.val = (0,i.val.2) := Prod.ext (Subdivision.source.mp i.property) rfl
    exact (show ∀ x : Label n, x = (0,x.2) → Nonempty (OldRead I L x.2 x) from
      fun x e => by rw [e];exact A.all hx per hn full support _) i.val t
  let B (i : H n n) := (h i).some
  let C : Presentation U X L (H n n) :=
    { j := I.j
      put := fun i => (B i).f
      inj := fun i => (B i).inj
      act := fun i => (B i).act
      span := by
        apply phases (NeZero.pos n) (primitive (NeZero.pos n)) per
        intro k
        apply le_iSup_of_le (oldIndex (k:ZMod n))
        rw [(B _).range]
        change Products.part g (Fractional.root n ^ k) ≤
          Products.part g (Fractional.root n ^ (k:ZMod n).val)
        rw [ZMod.val_natCast,pow_eq_pow_mod k (primitive (NeZero.pos n)).pow_eq_one] }
  exact ⟨⟨simple,full,C,fun _ => rfl,
    fun i v => Products.mem.mp ((B i).range.le ⟨v,rfl⟩)⟩⟩

theorem Generator.before (A : Generator I L) (hx : Good X) (per : g^n = 1) (hn : 1 < n)
    (simple : ∀ x, (L x).isMod.IsIrreducible)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x))
    (dis : Distinct U L) (support : GeneratorSupport U L)
    {t : ℕ} (lt : t < n) (res : TypeResidue (U:=U) L t) : Nonempty (BeforeType I L t) := by
  obtain ⟨B⟩ := A.source hx per hn simple full support
  exact ⟨⟨⟨B,dis⟩,lt,res,support⟩⟩

theorem Generator.old_outgoing (A : Generator I L) (hx : Good X) (per : g^n = 1) (hn : 1 < n)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x))
    (support : GeneratorSupport U L) (j : ZMod n) :
    ∃ y, ∃ J : ↥(intertwiningSpace (L (0,1)).isMod (L (0,j)).isMod (L y).isMod), J ≠ 0 :=
  let h := A.all hx per hn full support
  ⟨_,old_action hx per (h 1).some (h j).some (h (1+j)).some⟩

#print axioms Generator.before
#print axioms Generator.all
#print axioms Generator.source
end MonsterRoute.Canonical.Subdivision
