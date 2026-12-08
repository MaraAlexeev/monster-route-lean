import SimpleBottom
import ChannelTerms

/-! Quotient an arbitrary cyclic twisted module while retaining its
generator. All translated weights lift from the quotient. -/
noncomputable section
namespace MonsterRoute.Fractional.CyclicQuotient
open Channels
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

def stable (S : Submodule ℂ M) : Prop := ∀ u k x, x ∈ S → T.YM u k x ∈ S

variable {T} {S : Submodule ℂ M}

theorem maximal_avoiding (x : M) (nx : x ≠ 0) :
    ∃ S : Submodule ℂ M, stable T S ∧ x ∉ S ∧
      ∀ U, stable T U → x ∉ U → S ≤ U → U ≤ S := by
  let p : Set (Submodule ℂ M) := {S | stable T S ∧ x ∉ S}
  have bot : ⊥ ∈ p := ⟨fun _ _ y hy => by rw [show y = 0 from hy,map_zero]; exact Submodule.zero_mem _,
    fun h => nx h⟩
  have up (c : Set (Submodule ℂ M)) (hc : c ⊆ p) (chain : IsChain (· ≤ ·) c)
      (U) (hu : U ∈ c) : ∃ b ∈ p, ∀ W ∈ c, W ≤ b := by
    have mem := fun y : M => Submodule.mem_sSup_of_directed (z := y) ⟨U,hu⟩ chain.directedOn
    refine ⟨sSup c,⟨?_,?_⟩,fun _ h => le_sSup h⟩
    · intro v k y hy
      obtain ⟨W,h,m⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨W,h,(hc h).1 v k y m⟩
    · intro h
      obtain ⟨W,a,m⟩ := (mem x).mp h
      exact (hc a).2 m
  obtain ⟨W,_,h,m⟩ := zorn_le_nonempty₀ p up _ bot
  exact ⟨W,h.1,h.2,fun _ a b => m ⟨a,b⟩⟩

def down (h : stable T S) : A →ₗ[ℂ] ℤ → End ℂ (M ⧸ S) where
  toFun u k := S.mapQ S (T.YM u k) (fun _ hx => h _ _ _ hx)
  map_add' := by
    intro u v
    funext k
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    change S.mkQ (T.YM (u+v) k x) = S.mkQ (T.YM u k x) + S.mkQ (T.YM v k x)
    simp
  map_smul' := by
    intro a u
    funext k
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    change S.mkQ (T.YM (a • u) k x) = a • S.mkQ (T.YM u k x)
    simp

theorem project (h : stable T S) (u k x) : down h u k (S.mkQ x) = S.mkQ (T.YM u k x) := rfl

theorem down_weight (h : stable T S) (a) :
    (T.weight a).map S.mkQ ≤ (down h V.conformalVector N).eigenspace a := by
  rintro _ ⟨x,m,rfl⟩
  rw [End.mem_eigenspace_iff,project,← map_smul]
  exact congrArg S.mkQ (T.L0_weight _ _ m)

theorem lifted_weight {a : ℂ} (m : (T.weight a).map S.mkQ ≠ ⊥) : T.weight a ≠ ⊥ :=
  fun e => m (by rw [e,Submodule.map_bot])

variable [NeZero N]

def quotient (h : stable T S) : TwistedModule g N (M ⧸ S) where
  YM := down h
  vacuum_YM := by
    intro k
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    rw [project,T.vacuum_YM]
    split <;> simp
  truncation := by
    intro u y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    obtain ⟨k,hk⟩ := T.truncation u x
    exact ⟨k,fun i hi => by rw [project,hk i hi,map_zero]⟩
  support := by
    intro j u hu k hk
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    rw [project,T.support j u hu k hk,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  jacobi := by
    intro j u hu v y l k m hk
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    have pos := NeZero.pos N
    have t := (identity_iff V T.YM N u v x pos T.truncation l k m).mp
      (T.jacobi j u hu v x l k m hk)
    have cut : Truncated (down h) := by
      intro w z
      obtain ⟨q,rfl⟩ := S.mkQ_surjective z
      obtain ⟨a,b⟩ := T.truncation w q
      exact ⟨a,fun i hi => by rw [project,b i hi,map_zero]⟩
    apply (identity_iff V (down h) N u v (S.mkQ x) pos cut l k m).mpr
    have eq := congrArg S.mkQ t
    rw [map_sub,map_smul,map_finsum _ (direct_fin _ _ _ _ _ pos T.truncation ..),
      map_finsum _ (direct_fin _ _ _ _ _ pos T.truncation ..),
      map_finsum _ (back_fin ..)] at eq
    simpa only [direct,back,project,map_smul] using eq
  weight := fun a => (T.weight a).map S.mkQ
  isInternal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact (down h V.conformalVector N).eigenspaces_iSupIndep.mono (fun a => down_weight h a)
    · rw [← Submodule.map_iSup,T.isInternal.submodule_iSup_eq_top,Submodule.map_top,
        LinearMap.range_eq_top.mpr S.mkQ_surjective]
  L0_weight := fun a _ m => End.mem_eigenspace_iff.mp (down_weight h a m)
  finrank := by
    intro a
    let := T.finrank a
    infer_instance
  boundedBelow := by
    obtain ⟨b,hb⟩ := T.boundedBelow
    exact ⟨b,fun a m => hb _ (lifted_weight m)⟩

def Generates (T : TwistedModule g N M) (x : M) : Prop := ∀ U, stable T U → x ∈ U → U = ⊤

theorem quotient_simple (x : M) (gen : Generates T x) (h : stable T S)
    (max : ∀ U, stable T U → x ∉ U → S ≤ U → U ≤ S)
    (U : Submodule ℂ (M ⧸ S)) (hu : stable (quotient h) U) : U = ⊥ ∨ U = ⊤ := by
  let W := U.comap S.mkQ
  have st : stable T W := fun u k y hy => hu u k (S.mkQ y) hy
  have le : S ≤ W := by
    intro y hy
    have ker : S.mkQ y = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hy)
    exact show S.mkQ y ∈ U by rw [ker]; exact U.zero_mem
  have inj := Submodule.comap_injective_of_surjective S.mkQ_surjective
  by_cases m : x ∈ W
  · exact Or.inr (inj ((gen _ st m).trans (Submodule.comap_top _).symm))
  · exact Or.inl (inj (by rw [Submodule.comap_bot,Submodule.ker_mkQ]; exact le_antisymm (max W st m le) le))

theorem sample (per : g^N = 1) (x : M) (nx : x ≠ 0) (gen : Generates T x) :
    ∃ (s : Sample g N) (q : M →ₗ[ℂ] s.carrier), q x ≠ 0 ∧
      (∀ u k y, q (T.YM u k y) = s.twist.YM u k (q y)) ∧
      ∀ a, s.twist.weight a = (T.weight a).map q := by
  obtain ⟨S,h,out,max⟩ := maximal_avoiding (T := T) x nx
  have nonzero : S.mkQ x ≠ 0 := fun e => out
    (by rw [← Submodule.ker_mkQ S]; exact LinearMap.mem_ker.mpr e)
  obtain ⟨a,lo,live⟩ := simple_bottom (quotient h) (NeZero.pos _) per (quotient_simple x gen h max) (S.mkQ x) nonzero
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let s : Sample g N := {
    carrier := M ⧸ S
    twist := quotient h
    simple := quotient_simple x gen h max
    w := a, low := lo, x := y, mem := hy, ne := ny }
  exact ⟨s,S.mkQ,nonzero,fun _ _ _ => rfl,fun _ => rfl⟩

#print axioms sample
end MonsterRoute.Fractional.CyclicQuotient
