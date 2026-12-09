import OrbitGeneration

/-! Every summand embeds in the same irreducible twist. The occupied
weights of that twist are exactly the union of the summand weights. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional Channels Fractional.CyclicQuotient
universe v u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    {B : Axis A a R H} {g : Aut H} {N : ℕ} [NeZero N]
    (F : Orbit A a R) (period : ∀ i : G, N • i = 0)
    (c : C2Cofinite W) (match_phase : B.Aligned F g N)

structure Spectrum (B : Axis A a R H) (F : Orbit A a R) (s : Sample g N) where
  put : ∀ i, (F.row i).carrier →ₗ[ℂ] s.carrier
  inj : ∀ i, Function.Injective (put i)
  act : ∀ i u k x, put i ((F.row i).isMod.act u k x) =
    s.twist.YM (B.split.put 0 (B.base u)) (k*N) (put i x)
  weights : ∀ w, s.twist.weight w ≠ ⊥ ↔ ∃ i, (F.row i).isMod.weight w ≠ ⊥

include period c match_phase in
theorem covering_sample (per : g^N = 1) :
    ∃ (s : Sample g N) (P : B.Spectrum F s),
      (⨆ i, LinearMap.range (P.put i)) = ⊤ := by
  have pos := NeZero.pos N
  let T := B.twisted F c pos match_phase
  obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (F.row 0).realized
  have ne : RowSum.put F.row 0 x ≠ 0 := fun h => nx ((RowSum.same _ _ _).symm.trans (congrFun h 0))
  obtain ⟨s,q,live,eq,weights⟩ := CyclicQuotient.sample per _ ne
    (generates F pos period c match_phase 0 x nx)
  have inj (i : G) (y : (F.row i).carrier) (ny : y ≠ 0) : q (RowSum.put F.row i y) ≠ 0 := by
    intro z
    have st : CyclicQuotient.stable T (LinearMap.ker q) := by
      intro u k v m
      rw [LinearMap.mem_ker] at m ⊢
      rw [eq,m,map_zero]
    have all := generates F pos period c match_phase i y ny _ st (LinearMap.mem_ker.mpr z)
    exact live (LinearMap.mem_ker.mp (all.ge trivial))
  have onto : LinearMap.range q = ⊤ := by
    have st : CyclicQuotient.stable s.twist (LinearMap.range q) := by
      rintro u k _ ⟨z,rfl⟩
      exact ⟨_,eq u k z⟩
    exact (s.simple _ st).resolve_left fun h =>
      live (h.le (show q (RowSum.put F.row 0 x) ∈ LinearMap.range q from ⟨_,rfl⟩))
  let put := fun i => q.comp (RowSum.put F.row i)
  have span : (⨆ i, LinearMap.range (put i)) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z,rfl⟩ := LinearMap.range_eq_top.mp onto y
    rw [← RowSum.total F.row z,map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun j => LinearMap.range (put j)) i) ⟨z i,rfl⟩
  refine ⟨s,⟨put,?_,?_,?_⟩,span⟩

  · intro i
    apply LinearMap.ker_eq_bot.mp
    exact bot_unique fun y m => Classical.byContradiction fun n => inj i y n (LinearMap.mem_ker.mp m)
  · intro i u k y
    unfold put
    rw [LinearMap.comp_apply,← B.integral_on F N pos]
    exact eq _ _ _
  · intro w
    rw [weights]
    constructor
    · intro nz
      obtain ⟨_,⟨y,m,rfl⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
      change y ∈ RowSum.weight F.row w at m
      by_contra! z
      exact ne (by rw [show y=0 from funext fun i => (z i).le (m i),map_zero])
    · rintro ⟨i,nz⟩
      obtain ⟨y,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
      exact fun z => inj i y n (z.le ⟨_,RowSum.put_weight _ i m,rfl⟩)

include period c match_phase in
theorem spectrum (per : g^N = 1) : ∃ s : Sample g N, Nonempty (B.Spectrum F s) := by
  obtain ⟨s,P,_⟩ := covering_sample F period c match_phase per
  exact ⟨s,⟨P⟩⟩

#print axioms spectrum
#print axioms covering_sample
end MonsterRoute.OppositeTensor.Phases.Axis
