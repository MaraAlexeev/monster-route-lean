import TwistSeparation

/-! Two disjoint families of irreducibles can be separated even
when isomorphic modules occur repeatedly within either family. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

theorem separate_families (pos : 0 < N) (per : g^N = 1)
    (x : P) (s t : Finset I) (apart : ∀ i ∈ s, ∀ j ∈ t, ¬ Same (D i) (D j)) :
    ∃ y ∈ omitSet D x t, ∀ i ∈ s, y i = x i := by
  classical
  have closed (b) (u k) (y) (hy : y ∈ omitSet D x b) : op D u k y ∈ omitSet D x b :=
    ⟨stable D pos per x u k hy.1,fun i hi => by simp [op,hy.2 i hi]⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨x,⟨initial D x,by simp⟩,fun _ _ => rfl⟩
  | @insert j t _ ih =>
    obtain ⟨y,hy,eq⟩ := ih (fun i hi k hk => apart i hi k (Finset.mem_insert_of_mem hk))
    by_cases z : y j = 0
    · exact ⟨y,⟨hy.1,fun k hk => by rcases Finset.mem_insert.mp hk with rfl|h; exact z; exact hy.2 k h⟩,eq⟩
    have step (b : Finset I) (sub : b ⊆ s) : ∃ v ∈ omitSet D x (b ∪ t), v j ≠ 0 := by
      induction b using Finset.induction_on with
      | empty => exact ⟨y,by simpa using hy,z⟩
      | @insert i b _ recB =>
        obtain ⟨v,hv,nz⟩ := recB (fun k h => sub (Finset.mem_insert_of_mem h))
        by_contra! bad
        apply apart i (sub (Finset.mem_insert_self _ _)) j (Finset.mem_insert_self _ _)
        apply linked D _ (closed (b ∪ t)) i j v hv nz
        intro w hw e
        apply bad w
        refine ⟨hw.1,fun k hk => ?_⟩
        rw [Finset.insert_union] at hk
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e
        exact hw.2 k h
    obtain ⟨v,hv,ne⟩ := step s (by rfl)
    obtain ⟨w,hw,h⟩ := coordinate D _ (closed _) j v hv ne (y j)
    refine ⟨y-w,⟨(span D x).sub_mem hy.1 hw.1,fun k hk => ?_⟩,fun i hi => ?_⟩
    · rcases Finset.mem_insert.mp hk with rfl|m
      · simp [h]
      simp [hy.2 k m,hw.2 k (Finset.mem_union_right _ m)]
    · simp [eq i hi,hw.2 i (Finset.mem_union_left _ hi)]

#print axioms separate_families
end MonsterRoute.Fractional
