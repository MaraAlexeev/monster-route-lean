import PrimeSimpleTables

/-! Specify a conformal extension only by its ordinary summands.
Distinct simple modules are independent. Their projections and all
base intertwining identities therefore follow from spanning alone. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Module
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}
    {S : AddSubgroup (Label n)}

structure Presentation (U X : Obj) (L : Label n → LWModule U.V) (S : AddSubgroup (Label n)) where
  j : Inclusion U.V X.V
  put : ∀ i : S, (L i.val).carrier →ₗ[ℂ] X.A
  inj : ∀ i, Function.Injective (put i)
  act : ∀ i u k v, put i (mode ((L i.val).isMod.YM u) k v) = X.V.smul (j.f u) k (put i v)
  span : (⨆ i, LinearMap.range (put i)) = ⊤

namespace Presentation
variable (A : Presentation U X L S)


def total : (∀ i : S, (L i.val).carrier) →ₗ[ℂ] X.A := ∑ i, (A.put i).comp (LinearMap.proj i)

theorem eval (x : (∀ i : S, (L i.val).carrier)) : A.total x = ∑ i, A.put i (x i) := by
  simp only [total,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

theorem single (i v) : A.total (Pi.single i v) = A.put i v := by
  rw [A.eval,Finset.sum_eq_single i]
  · simp
  · exact fun k _ ne => by rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

theorem sur : Function.Surjective A.total :=
  LinearMap.range_eq_top.mp (top_unique (by
    rw [← A.span]
    refine iSup_le fun i => ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨_,A.single i v⟩))

def action (u : U.A) (k : ℤ) (x : (∀ i : S, (L i.val).carrier)) : (∀ i : S, (L i.val).carrier) :=
  fun i => mode ((L i.val).isMod.YM u) k (x i)

theorem act_total (u k x) : A.total (action (L:=L) (S:=S) u k x) = X.V.smul (A.j.f u) k (A.total x) := by
  rw [A.eval,A.eval]
  let r : X.A →+ X.A := AddMonoidHom.mk' (X.V.smul (A.j.f u) k)
    (fun _ _ => X.V.smul_add_right _ _ _ _)
  change _ = r _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => A.act i _ _ _

/-- In a minimal relation, projection onto one nonzero coordinate is
an isomorphism. Every other coordinate would give a forbidden map. -/
theorem injective (simple : ∀ i, (L i).isMod.IsIrreducible) (dis : Distinct U L) :
    Function.Injective A.total := by
  have vanish (t : Finset S) (x : (∀ i : S, (L i.val).carrier)) (z : A.total x = 0) (out : ∀ i ∉ t, x i = 0) : x = 0 := by
    induction t using Finset.strongInductionOn generalizing x with
    | _ t ih =>
      by_contra nx
      obtain ⟨i,ni⟩ : ∃ i, x i ≠ 0 := by
        by_contra! h
        exact nx (funext h)
      have hi : i ∈ t := Classical.byContradiction fun e => ni (out i e)
      let K : Submodule ℂ (∀ i : S, (L i.val).carrier) :=
        { carrier := {v | A.total v = 0 ∧ ∀ j ∉ t, v j = 0}
          zero_mem' := ⟨map_zero _,fun _ _ => rfl⟩
          add_mem' := fun a b => ⟨by rw [map_add,a.1,b.1,add_zero],
            fun j h => by rw [Pi.add_apply,a.2 j h,b.2 j h,add_zero]⟩
          smul_mem' := fun c _ a => ⟨by rw [map_smul,a.1,smul_zero],
            fun j h => by rw [Pi.smul_apply,a.2 j h,smul_zero]⟩ }
      let v : K := ⟨x,z,out⟩
      have stable (u k) (y : K) : action (L:=L) (S:=S) u k y.val ∈ K :=
        ⟨by rw [A.act_total,y.property.1,X.V.smul_zero_right],
          fun j h => by rw [action,y.property.2 j h,map_zero]⟩
      let p (j : S) := (LinearMap.proj j).comp K.subtype
      have inj : Function.Injective (p i) := by
        apply LinearMap.ker_eq_bot.mp
        apply bot_unique
        intro y hy
        apply Subtype.ext
        exact ih (t.erase i) (Finset.erase_ssubset hi) y.val y.property.1 (fun j h => by
          by_cases e : j = i
          · subst j;exact hy
          exact y.property.2 j (fun m => h (Finset.mem_erase.mpr ⟨e,m⟩)))
      let B : WeakModule.Submodule' (L i.val).isMod.toWeakModule :=
        { carrier := LinearMap.range (p i)
          act_mem := by
            rintro u k _ ⟨y,rfl⟩
            exact ⟨⟨_,stable u k y⟩,rfl⟩ }
      have sur : Function.Surjective (p i) := LinearMap.range_eq_top.mp
        (((simple i.val).2 B).resolve_left (fun e => ni (e.le (show x i ∈ B.carrier from ⟨v,rfl⟩))))
      let f := LinearEquiv.ofBijective (p i) ⟨inj,sur⟩
      have off (j) (ne : j ≠ i) : x j = 0 := by
        by_contra nz
        apply ne
        apply Subtype.ext
        symm
        refine dis _ _ ((p j).comp f.symm.toLinearMap) ?_ ⟨f v,?_⟩
        · intro u k a
          obtain ⟨y,rfl⟩ := f.surjective a
          let b : K := ⟨_,stable u k y⟩
          change p j (f.symm (f b)) = mode ((L j.val).isMod.YM u) k (p j (f.symm (f y)))
          rw [f.symm_apply_apply,f.symm_apply_apply]
          rfl
        · simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,f.symm_apply_apply] using
            (show p j v ≠ 0 from nz)
      rw [A.eval,Finset.sum_eq_single i] at z
      · exact ni (A.inj i (z.trans (map_zero _).symm))
      · exact fun j _ h => by rw [off _ h,map_zero]
      · simp
  exact LinearMap.ker_eq_bot.mp (bot_unique fun x hx => vanish Finset.univ x hx
    (fun _ h => (h (Finset.mem_univ _)).elim))

structure Coordinates where
  get : ∀ i : S, X.A →ₗ[ℂ] (L i.val).carrier
  same : ∀ i v, get i (A.put i v) = v
  off : ∀ i j, i ≠ j → ∀ v, get i (A.put j v) = 0
  total : ∀ x, ∑ i, A.put i (get i x) = x
  read : ∀ i u k v, get i (X.V.smul (A.j.f u) k v) = mode ((L i.val).isMod.YM u) k (get i v)

def coordinates (simple : ∀ i, (L i).isMod.IsIrreducible) (dis : Distinct U L) : A.Coordinates := by
  let f := LinearEquiv.ofBijective A.total ⟨A.injective simple dis,A.sur⟩
  have eq (i v) : f.symm (A.put i v) = Pi.single i v :=
    f.symm_apply_eq.mpr (A.single i v).symm
  refine ⟨fun i => (LinearMap.proj i).comp f.symm.toLinearMap,?_,?_,?_,?_⟩
  · intro i v
    exact (congrFun (eq i v) i).trans (Pi.single_eq_same _ _)
  · intro i j ne v
    exact (congrFun (eq j v) i).trans (Pi.single_eq_of_ne ne _)
  · intro x
    exact (A.eval (f.symm x)).symm.trans (f.apply_symm_apply _)
  · intro i u k x
    obtain ⟨v,rfl⟩ := f.surjective x
    change f.symm (X.V.smul (A.j.f u) k (A.total v)) i = mode ((L i.val).isMod.YM u) k (f.symm (f v) i)
    rw [← A.act_total,show A.total = f.toLinearMap from rfl]
    simp only [LinearEquiv.coe_coe,f.symm_apply_apply]
    rfl

#print axioms injective
#print axioms coordinates
end Presentation
end MonsterRoute.Canonical.Subdivision
