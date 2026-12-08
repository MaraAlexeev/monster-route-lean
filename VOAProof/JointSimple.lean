import JointSpan

/-! If a simple module cannot be separated from finitely many copies
of another simple module by acting simultaneously, they are isomorphic.
Keep the smallest possible set of nonzero coordinates in the first
module while retaining a nonzero last coordinate. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)
variable {N I : Type} [AddCommGroup N] [Module ℂ N] [Fintype I]
    (S : TwistedModule g 2 N)
local notation "P" => (I → M) × N

def SimpleTw : Prop :=
  ∀ U : Submodule ℂ M, (∀ u k x, x ∈ U → T.YM u k x ∈ U) → U = ⊥ ∨ U = ⊤

theorem SimpleTw.full (h : SimpleTw T) (U : Submodule ℂ M)
    (stable : ∀ u k x, x ∈ U → T.YM u k x ∈ U) {x} (mem : x ∈ U) (nz : x ≠ 0) :
    U = ⊤ := (h U stable).resolve_left (fun e => nz (by rwa [e,Submodule.mem_bot] at mem))

theorem schur (ht : SimpleTw T) (hs : SimpleTw S) (f : M →ₗ[ℂ] N)
    (act : ∀ u k x, f (T.YM u k x) = S.YM u k (f x)) {v} (ne : f v ≠ 0) :
    Function.Bijective f := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine (ht _ ?_).resolve_right (fun e => ne (show v ∈ LinearMap.ker f by rw [e]; trivial))
    intro u k x hx
    rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp hx,map_zero]
  · apply LinearMap.range_eq_top.mp
    refine SimpleTw.full S hs _ ?_ (LinearMap.mem_range_self f v) ne
    rintro u k _ ⟨x,rfl⟩
    exact ⟨_,act u k x⟩

omit [Fintype I] in
theorem one_coordinate (ht : SimpleTw T) (hs : SimpleTw S)
    (U : Submodule ℂ P) (stable : ∀ u k y, y ∈ U → op T S u k y ∈ U)
    (i : I) (x : P) (hx : x ∈ U) (nz : x.2 ≠ 0)
    (ker : ∀ y ∈ U, y.1 i = 0 → y.2 = 0) :
    ∃ f : M ≃ₗ[ℂ] N, ∀ u k v, f (T.YM u k v) = S.YM u k (f v) := by
  classical
  let π : P →ₗ[ℂ] M := (LinearMap.proj i).comp (LinearMap.fst ℂ _ _)
  have sur : U.map π = ⊤ := by
    refine SimpleTw.full T ht _ ?_ (Submodule.mem_map_of_mem (f := π) hx) (fun z => nz (ker _ hx z))
    rintro u k _ ⟨y,hy,rfl⟩
    exact ⟨_,stable u k y hy,rfl⟩
  have pre (v : M) : ∃ y ∈ U, y.1 i = v := by
    exact (show v ∈ U.map π by rw [sur]; trivial)
  choose lift mem eq using pre
  have value (v) (y : P) (hy : y ∈ U) (e : y.1 i = v) : (lift v).2 = y.2 := by
    apply sub_eq_zero.mp
    apply ker _ (U.sub_mem (mem v) hy)
    change (lift v).1 i - y.1 i = 0
    rw [eq,e,sub_self]
  let f : M →ₗ[ℂ] N := {
    toFun := fun v => (lift v).2
    map_add' := fun a b => value _ _ (U.add_mem (mem a) (mem b))
      (show (lift a).1 i + (lift b).1 i = _ by rw [eq,eq])
    map_smul' := fun c a => value _ _ (U.smul_mem c (mem a))
      (show c • (lift a).1 i = _ by rw [eq]) }
  have act (u k v) : f (T.YM u k v) = S.YM u k (f v) :=
    value _ _ (stable u k _ (mem v)) (congrArg (T.YM u k) (eq v))
  have ne : f (x.1 i) ≠ 0 := fun z => nz ((value _ x hx rfl).symm.trans z)
  exact ⟨LinearEquiv.ofBijective f (schur T S ht hs f act ne),act⟩

theorem inseparable (ht : SimpleTw T) (hs : SimpleTw S)
    (U : Submodule ℂ P) (stable : ∀ u k y, y ∈ U → op T S u k y ∈ U)
    (x : P) (hx : x ∈ U) (nz : x.2 ≠ 0) (no : ((0,x.2) : P) ∉ U) :
    ∃ f : M ≃ₗ[ℂ] N, ∀ u k v, f (T.YM u k v) = S.YM u k (f v) := by
  classical
  let purePart := U.comap (LinearMap.inr ℂ (I → M) N)
  have no_pure (y : P) (m : y ∈ U) (ne : y.2 ≠ 0) : y.1 ≠ 0 := by
    intro zero
    have e : purePart = ⊤ := by
      refine SimpleTw.full S hs _ ?_ (show y.2 ∈ purePart from (show ((0,y.2) : P) ∈ U by rw [← zero]; exact m)) ne
      intro u k v hv
      change ((0,S.YM u k v) : P) ∈ U
      have t := stable u k (0,v) hv
      have z : op T S u k ((0,v) : P) = (0,S.YM u k v) := by ext <;> simp [op]
      rwa [z] at t
    exact no (show x.2 ∈ purePart by rw [e]; trivial)
  let supp (y : P) := Finset.univ.filter (fun i => y.1 i ≠ 0)
  have ex : ∃ n : ℕ, ∃ y ∈ U, y.2 ≠ 0 ∧ (supp y).card = n := ⟨_,x,hx,nz,rfl⟩
  obtain ⟨y,m,ne,size⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ : ∃ i, y.1 i ≠ 0 := by
    by_contra! h
    exact no_pure _ m ne (funext h)
  let R : Submodule ℂ P := {
    carrier := {v | v ∈ U ∧ ∀ j, y.1 j = 0 → v.1 j = 0}
    zero_mem' := ⟨U.zero_mem,fun _ _ => rfl⟩
    add_mem' := fun a b => ⟨U.add_mem a.1 b.1,fun j h => by simp [a.2 j h,b.2 j h]⟩
    smul_mem' := fun c _ a => ⟨U.smul_mem c a.1,fun j h => by simp [a.2 j h]⟩ }
  refine one_coordinate T S ht hs R ?_ i y ⟨m,fun _ h => h⟩ ne ?_
  · intro u k v hv
    exact ⟨stable _ _ _ hv.1,fun j h => by change T.YM u k (v.1 j) = 0; rw [hv.2 j h,map_zero]⟩
  · intro v hv z
    by_contra nv
    have lt : supp v ⊂ supp y := by
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
        (Finset.mem_filter.mp hj).2 (hv.2 j h)⟩,fun le => ?_⟩
      exact (Finset.mem_filter.mp (le (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))).2 z
    have ge := Nat.find_min' ex (show ∃ a ∈ U, a.2 ≠ 0 ∧ (supp a).card = (supp v).card from
      ⟨v,hv.1,nv,rfl⟩)
    have := Finset.card_lt_card lt
    omega

#print axioms inseparable
end MonsterRoute.Twist
