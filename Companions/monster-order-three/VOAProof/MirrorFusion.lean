import Orbifolds
import RestrictArrow
import VOA.Modules.ZhuBijection

/-! Pulling ordinary modules along the same conformal automorphism
preserves nonzero fusion. On a split cyclic grid this promotes the
interchange of the two generators to a global coordinate swap. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA Canonical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    (α : Inclusion U U)

def pullOrd {M : Type} [AddCommGroup M] [Module ℂ M] (X : OrdVModule U M) : OrdVModule U M where
  YM := X.YM.comp α.f
  vacuum_YM := by rw [LinearMap.comp_apply,α.hom.map_vacuum,X.vacuum_YM]
  truncation := fun _ _ => X.truncation _ _
  jacobi := by
    intro u v x l m n
    simp only [LinearMap.comp_apply,α.hom.map_smul]
    exact X.jacobi _ _ _ _ _ _
  weight := X.weight
  isInternal := X.isInternal
  L0_weight := by
    intro a x hx
    rw [LinearMap.comp_apply,α.conformal]
    exact X.L0_weight a x hx
  finrank := X.finrank
  boundedBelow := X.boundedBelow

def pull (X : LWModule U) : LWModule U where
  carrier := X.carrier
  isMod := pullOrd α X.isMod
  h := X.h
  isLow := X.isLow
  realized := X.realized

theorem pull_simple (onto : Function.Surjective α.f) (X : LWModule U) (h : X.isMod.IsIrreducible) :
    (pull α X).isMod.IsIrreducible := by
  refine ⟨h.1,fun P => h.2 ⟨P.carrier,?_⟩⟩
  intro u k x hx
  obtain ⟨w,rfl⟩ := onto u
  exact P.act_mem w k hx

abbrev Op (X Y Z : LWModule U) := ↥(intertwiningSpace X.isMod Y.isMod Z.isMod)

theorem pull_nonzero {X Y Z : LWModule U} (I : Op X Y Z) (ne : I ≠ 0) :
    ∃ J : Op (pull α X) (pull α Y) (pull α Z), J ≠ 0 := by
  have s : IsIntertwiningOperator (pull α X).isMod (pull α Y).isMod (pull α Z).isMod I.val := by
    refine ⟨I.property.truncation,?_,fun a x y l m t => I.property.jacobi (α.f a) x y l m t⟩
    intro u n
    have eq : (pull α X).isMod.Lm1 u = X.isMod.Lm1 u := by
      change mode (X.isMod.YM (α.f U.conformalVector)) 0 u = _
      rw [α.conformal]
    rw [eq]
    exact I.property.L_neg_one u n
  exact ⟨⟨I.val,s⟩,fun h => by have z := congrArg Subtype.val h; exact ne (Subtype.ext z)⟩

theorem move_nonzero {X Y Z X' Y' Z' : LWModule U} (I : Op X Y Z) (ne : I ≠ 0)
    (a : LWModule.Iso U X X') (b : LWModule.Iso U Y Y') (c : LWModule.Iso U Z Z') :
    ∃ J : Op X' Y' Z', J ≠ 0 := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  obtain ⟨h⟩ := c
  obtain ⟨J,e⟩ := Channels.restrict_arrow I.property
    (show Channels.Respects _ _ f.symm.toLinearEquiv.toLinearMap from f.symm.map_act)
    (show Channels.Respects _ _ g.symm.toLinearEquiv.toLinearMap from g.symm.map_act)
    (show Channels.Respects _ _ h.symm.toLinearEquiv.toLinearMap from h.symm.map_act)
    h.symm.toLinearEquiv.injective (fun _ _ _ => h.symm.toLinearEquiv.surjective _)
  refine ⟨J,fun z => ne (Subtype.ext ?_)⟩
  funext n
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  obtain ⟨x,rfl⟩ := f.symm.toLinearEquiv.surjective u
  obtain ⟨y,rfl⟩ := g.symm.toLinearEquiv.surjective v
  have eq := (e n x y).symm
  rw [z] at eq
  exact eq.trans (map_zero _)

def Carries (X Y : LWModule U) : Prop :=
  ∃ f : X.carrier ≃ₗ[ℂ] Y.carrier, ∀ u k v, f (mode (X.isMod.YM u) k v) =
    mode (Y.isMod.YM (α.f u)) k (f v)

theorem carries_iff (X Y : LWModule U) : Carries α X Y ↔ LWModule.Iso U X (pull α Y) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨⟨f,h⟩⟩
  · rintro ⟨f⟩
    exact ⟨f.toLinearEquiv,f.map_act⟩

variable {n : ℕ} [NeZero n]

theorem swap_of_add (f : ZMod n × ZMod n → ZMod n × ZMod n)
    (add : ∀ x y, f (x+y) = f x + f y)
    (a : f (1,0) = (0,1)) (b : f (0,1) = (1,0)) (x : ZMod n × ZMod n) :
    f x = x.swap := by
  have zero : f 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← h,add_zero])
  have mul (m : ℕ) (y) : f (m • y) = m • f y := by
    induction m with
    | zero => simp [zero]
    | succ m ih => rw [succ_nsmul,add,ih,succ_nsmul]
  have split : x.1.val • ((1,0) : ZMod n × ZMod n) + x.2.val • ((0,1) : ZMod n × ZMod n) = x := by
    ext <;> simp [nsmul_eq_mul]
  conv_lhs => rw [← split,add,mul,mul,a,b]
  ext <;> simp [nsmul_eq_mul]

theorem all_labels (onto : Function.Surjective α.f) (L : ZMod n × ZMod n → LWModule U)
    (simple : ∀ x, (L x).isMod.IsIrreducible)
    (full : ∀ M : LWModule U, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U M (L x))
    (faithful : ∀ x y, LWModule.Iso U (L x) (L y) → x = y)
    (exists_op : ∀ x y, ∃ I : Op (L x) (L y) (L (x+y)), I ≠ 0)
    (fusion : ∀ x y z, ∀ I : Op (L x) (L y) (L z), I ≠ 0 → z = x+y)
    (a : Carries α (L (1,0)) (L (0,1))) (b : Carries α (L (0,1)) (L (1,0))) :
    ∀ x, Carries α (L x) (L x.swap) := by
  choose f h using fun x => full _ (pull_simple α onto (L x) (simple x))
  have add (x y) : f (x+y) = f x + f y := by
    obtain ⟨I,ne⟩ := exists_op x y
    obtain ⟨J,nj⟩ := pull_nonzero α I ne
    obtain ⟨K,nk⟩ := move_nonzero J nj (h x) (h y) (h (x+y))
    exact fusion _ _ _ K nk
  have eq (x y) (c : Carries α (L x) (L y)) : f y = x := by
    obtain ⟨u⟩ := h y
    obtain ⟨v⟩ := (carries_iff α _ _).mp c
    exact faithful _ _ ⟨u.symm.trans v.symm⟩
  intro x
  apply (carries_iff α _ _).mpr
  have e := swap_of_add f add (eq _ _ b) (eq _ _ a) x.swap
  rw [Prod.swap_swap] at e
  obtain ⟨t⟩ := h x.swap
  simpa only [e] using (show LWModule.Iso U (L (f x.swap)) (pull α (L x.swap)) from ⟨t.symm⟩)

#print axioms all_labels
end MonsterRoute.Reflection.Single
end
