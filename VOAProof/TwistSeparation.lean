import TwistTuple

/-! Separate a finite family of inequivalent irreducible twists by
single modes. A failure to remove a coordinate gives an intertwiner. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)
variable {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

def Same (s t : Sample g N) : Prop :=
  ∃ f : s.carrier ≃ₗ[ℂ] t.carrier, ∀ u k v, f (s.twist.YM u k v) = t.twist.YM u k (f v)

theorem schur (s t : Sample g N) (f : s.carrier →ₗ[ℂ] t.carrier)
    (act : ∀ u k v, f (s.twist.YM u k v) = t.twist.YM u k (f v))
    {x} (ne : f x ≠ 0) : Same s t := by
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (s.simple _ ?_).resolve_right (fun e => ne (show x ∈ LinearMap.ker f by rw [e]; trivial))
    intro u k v hv
    rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp hv,map_zero]
  have sur : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    refine (t.simple _ ?_).resolve_left (fun e => ne (by
      have h := LinearMap.mem_range_self f x
      rwa [e,Submodule.mem_bot] at h))
    rintro u k _ ⟨v,rfl⟩
    exact ⟨_,act u k v⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,act⟩

omit [Fintype I] in
theorem coordinate (U : Submodule ℂ P) (closed : ∀ u k y, y ∈ U → op D u k y ∈ U)
    (i : I) (x : P) (hx : x ∈ U) (nz : x i ≠ 0) (v : (D i).carrier) :
    ∃ y ∈ U, y i = v := by
  let π : P →ₗ[ℂ] (D i).carrier := LinearMap.proj i
  have top : U.map π = ⊤ := by
    refine ((D i).simple _ ?_).resolve_left (fun e => nz (by
      have t := Submodule.mem_map_of_mem (f := π) hx
      rw [e,Submodule.mem_bot] at t
      exact t))
    rintro u k _ ⟨y,hy,rfl⟩
    exact ⟨_,closed u k y hy,rfl⟩
  exact (show v ∈ U.map π by rw [top]; trivial)

omit [Fintype I] in
theorem linked (U : Submodule ℂ P) (closed : ∀ u k y, y ∈ U → op D u k y ∈ U)
    (i j : I) (x : P) (hx : x ∈ U) (nz : x j ≠ 0)
    (ker : ∀ y ∈ U, y i = 0 → y j = 0) : Same (D i) (D j) := by
  choose lift mem eq using coordinate D U closed i x hx (fun h => nz (ker x hx h))
  have value (v) (y : P) (hy : y ∈ U) (e : y i = v) : lift v j = y j := by
    apply sub_eq_zero.mp
    apply ker _ (U.sub_mem (mem v) hy)
    change lift v i - y i = 0
    rw [eq,e,sub_self]
  let f : (D i).carrier →ₗ[ℂ] (D j).carrier :=
    { toFun := fun v => lift v j
      map_add' := fun a b => value _ _ (U.add_mem (mem a) (mem b))
        (show lift a i + lift b i = _ by rw [eq,eq])
      map_smul' := fun c a => value _ _ (U.smul_mem c (mem a))
        (show c • lift a i = _ by rw [eq]) }
  have act (u k v) : f ((D i).twist.YM u k v) = (D j).twist.YM u k (f v) :=
    value _ _ (closed u k _ (mem v)) (congrArg ((D i).twist.YM u k) (eq v))
  exact schur _ _ f act (show f (x i) ≠ 0 from fun z => nz ((value _ x hx rfl).symm.trans z))

def omitSet (x : P) (s : Finset I) : Submodule ℂ P where
  carrier := {y | y ∈ span D x ∧ ∀ i ∈ s, y i = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := fun h k => ⟨Submodule.add_mem _ h.1 k.1,fun i hi => by simp [h.2 i hi,k.2 i hi]⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1,fun i hi => by simp [h.2 i hi]⟩

theorem separate (pos : 0 < N) (per : g^N = 1)
    (distinct : ∀ i j, Same (D i) (D j) → i = j) (x : P) (j : I) (nz : x j ≠ 0) :
    ∃ y ∈ span D x, y j = x j ∧ ∀ i, i ≠ j → y i = 0 := by
  classical
  have closed (s) (u k) (y) (hy : y ∈ omitSet D x s) : op D u k y ∈ omitSet D x s :=
    ⟨stable D pos per x u k hy.1,fun i hi => by simp [op,hy.2 i hi]⟩
  have step (s : Finset I) (h : j ∉ s) : ∃ y ∈ omitSet D x s, y j ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,⟨initial D x,by simp⟩,nz⟩
    | @insert i s _ ih =>
      obtain ⟨y,hy,ne⟩ := ih (fun t => h (Finset.mem_insert_of_mem t))
      by_contra! bad
      apply h
      have eq := distinct i j (linked D _ (closed s) i j y hy ne (by
        intro v hv e
        exact bad v ⟨hv.1,fun k hk => by
          rcases Finset.mem_insert.mp hk with rfl|t
          · exact e
          exact hv.2 k t⟩))
      simp [eq]
  obtain ⟨y,hy,ne⟩ := step (Finset.univ.erase j) (by simp)
  obtain ⟨v,hv,e⟩ := coordinate D _ (closed _) j y hy ne (x j)
  exact ⟨v,hv.1,e,fun i hi => hv.2 i (by simp [hi])⟩

#print axioms separate
end MonsterRoute.Fractional
