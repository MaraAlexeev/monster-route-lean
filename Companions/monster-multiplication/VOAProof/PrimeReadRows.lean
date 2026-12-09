import PrimeFixedSeed
import PrimeBoxes

/-! Read a row from ordinary constituents. A sum of images suffices.
No choices of projections, simultaneous phase numbers or intertwining
operators among moving labels enter the reading of twisted rows. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Fractional Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n i : ℕ} {X F : Obj} {g : Aut X.V}
    {I : FixedCopy F.V g} {L : Label n → LWModule F.V}

structure Constituents (I : FixedCopy F.V g) (L : Label n → LWModule F.V)
    (i : ℕ) (s : Sample (g^i) n) : Prop where
  live : ∀ j, ∃ f : intoTwist I s (L (i,j)), f ≠ 0
  span : (⨆ j, ⨆ f : intoTwist I s (L (i,j)), LinearMap.range f.val) = ⊤

namespace Constituents
variable {s : Sample (g^i) n} (H : Constituents I L i s)

include H in
theorem read {w : ℂ} (m : s.twist.weight w ≠ ⊥) :
    ∃ j, (L (i,j)).isMod.weight w ≠ ⊥ := by
  by_contra! no
  let E := s.twist.YM X.V.conformalVector n
  let B := {a : ℂ | a ≠ w}
  let T := ⨆ a ∈ B, E.eigenspace a
  have all : (⊤ : Submodule ℂ s.carrier) ≤ T := by
    rw [← H.span]
    refine iSup_le fun j => iSup_le fun f => ?_
    suffices (⊤ : Submodule ℂ (L (i,j)).carrier) ≤ T.comap f.val by
      rintro _ ⟨v,rfl⟩
      exact this (show v ∈ (⊤ : Submodule ℂ (L (i,j)).carrier) from trivial)
    rw [← (L (i,j)).isMod.isInternal.submodule_iSup_eq_top]
    apply iSup_le
    intro a
    by_cases e : a = w
    · rw [e,no];exact bot_le
    intro x hx
    apply (le_iSup₂_of_le _ (show a ∈ B from e) le_rfl : E.eigenspace a ≤ T)
    exact End.mem_eigenspace_iff.mpr (s.twist.L0_weight _ _ (intoTwist.grade f hx))
  obtain ⟨x,h,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m
  exact nx (Submodule.disjoint_def.mp (E.eigenspaces_iSupIndep.disjoint_biSup
    (show w ∉ B from fun h => h rfl)) x
      (End.mem_eigenspace_iff.mpr (s.twist.L0_weight _ _ h)) (all trivial))

include H in
theorem lowest (simple : ∀ x, (L x).isMod.IsIrreducible) (j : ZMod n) :
    s.w.re ≤ (L (i,j)).h.re := by
  obtain ⟨f,nf⟩ := H.live j
  obtain ⟨v,m,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L (i,j)).realized
  apply s.low
  intro e
  exact nv (intoTwist.injective f (simple _) nf ((e.le (intoTwist.grade f m)).trans (map_zero _).symm))

include H in
theorem read_same {t : Sample (g^i) n} (e : Same t s) : ∃ j, (L (i,j)).isMod.weight t.w ≠ ⊥ := by
  obtain ⟨a,act⟩ := e
  have m : a t.x ∈ s.twist.weight t.w := by
    rw [weight_iff,← act,t.twist.L0_weight _ _ t.mem,map_smul]
  exact H.read (fun z => t.ne (a.injective ((z.le m).trans (map_zero _).symm)))

include H in
theorem bottom (simple : ∀ x, (L x).isMod.IsIrreducible)
    {t : Sample (g^i) n} (e : Same t s) : ∃ j, t.w = (L (i,j)).h := by
  obtain ⟨j,m⟩ := H.read_same e
  obtain ⟨k,eq⟩ := (L (i,j)).isLow _ m
  have h := H.lowest simple j
  obtain ⟨a,act⟩ := e
  have other := t.low s.w (by
    intro z
    have b : a.symm s.x ∈ t.twist.weight s.w := by
      rw [weight_iff]
      apply a.injective
      rw [act,a.apply_symm_apply,s.twist.L0_weight _ _ s.mem,map_smul,a.apply_symm_apply]
    exact s.ne (a.symm.injective ((z.le b).trans (map_zero _).symm)))
  rw [eq,Complex.add_re,Complex.natCast_re] at other
  have z : k = 0 := by exact_mod_cast (show (k:ℝ) = 0 by have := Nat.cast_nonneg (α:=ℝ) k;linarith)
  exact ⟨j,by simpa [z] using eq⟩
end Constituents

variable [NeZero n]

/-- Common source-side input before or after type zero. The twists are
ordinary direct sums on the indicated rows. Their multiplicities and
the action of the generator on them are not specified. -/
structure RowList (I : FixedCopy F.V g) (L : Label n → LWModule F.V) where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule F.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso F.V M (L x)
  dis : Distinct F L
  src : Copy F X L (H n n)
  base : ∀ u, src.j.f u = I.j.f u
  phase : ∀ j x, g (src.put j x) = Fractional.root n ^ j.val.2.val • src.put j x
  rows : ∀ i : ℕ, 0 < i → i < n → ∃ s : Sample (g^i) n, Constituents I L i s

namespace RowList
variable (R : RowList I L)

theorem kernel (m : ℕ) (x : X.A) :
    (g^m) x = x ↔ ∀ j, (m:ZMod n)*j.val.2 ≠ 0 → R.src.gr.p j x = 0 := by
  let c (j : H n n) := (Fractional.root n ^ j.val.2.val)^m
  have eq (j : H n n) : c j = 1 ↔ (m:ZMod n)*j.val.2 = 0 := by
    rw [show c j = _ from (pow_mul _ _ _).symm,mul_comm j.val.2.val,
      (primitive (NeZero.pos n)).pow_eq_one_iff_dvd,← ZMod.natCast_eq_zero_iff,
      Nat.cast_mul,ZMod.natCast_zmod_val]
  have proj (j : H n n) (v) : (g^m) (R.src.gr.p j v) = c j • R.src.gr.p j v := by
    rw [← R.src.right]
    exact power (mem.mpr (R.phase j _)) m
  have expand : (g^m) x = ∑ j, c j • R.src.gr.p j x := by
    conv_lhs => rw [← R.src.gr.total x,map_sum]
    exact Finset.sum_congr rfl fun j _ => proj j x
  constructor
  · intro h j ne
    by_contra nz
    have a := congrArg (R.src.gr.p j) (expand.symm.trans h)
    rw [map_sum,Finset.sum_eq_single j] at a
    · rw [map_smul,R.src.gr.same] at a
      exact ne ((eq j).mp (smul_left_injective ℂ nz (a.trans (one_smul ℂ _).symm)))
    · exact fun k _ e => by rw [map_smul,R.src.gr.other _ _ e.symm,smul_zero]
    · simp
  · intro h
    refine expand.trans ((Finset.sum_congr rfl fun j _ => ?_).trans (R.src.gr.total x))
    by_cases e : (m:ZMod n)*j.val.2 = 0
    · rw [(eq j).mpr e,one_smul]
    · rw [h j e,smul_zero]

include R in
theorem missing {x : Label n} (i : x.1 ≠ 0) :
    ¬ Appears (F:=F) (Y:=X) I.j (L x) := by
  rintro ⟨f,inj,act⟩
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  apply nv
  apply inj
  rw [map_zero,← R.src.gr.total (f v)]
  apply Finset.sum_eq_zero
  intro j _
  rw [← R.src.right]
  suffices R.src.get j (f v) = 0 by rw [this,map_zero]
  by_contra nz
  have e := R.dis x j.val ((R.src.get j).comp f) (by
    intro u k y
    simp only [LinearMap.comp_apply,act,← R.base,R.src.read]) ⟨v,nz⟩
  exact i ((congrArg Prod.fst e).trans (source.mp j.property))

include R in
theorem read_first (hx : Good X) (hn : 1 < n) (per : g^n = 1) (s : Sample g n) :
    ∃ j, (L (1,j)).isMod.weight s.w ≠ ⊥ := by
  suffices ∀ a : Sample (g^1) n, ∃ j, (L (1,j)).isMod.weight a.w ≠ ⊥ by
    rw [pow_one] at this
    exact this s
  intro a
  obtain ⟨t,h⟩ := R.rows 1 one_pos hn
  have m := h.read_same (one_twist hx (NeZero.pos n) (by rwa [pow_one]) a t)
  rwa [Nat.cast_one] at m
end RowList

#print axioms Constituents.read
#print axioms Constituents.bottom
#print axioms RowList.kernel
#print axioms RowList.missing
#print axioms RowList.read_first
end MonsterRoute.Canonical.Subdivision
