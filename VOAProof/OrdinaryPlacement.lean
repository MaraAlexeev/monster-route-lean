import OrdinaryGrades

/-! Canonical old fields, projections and ordinary row embeddings.
The rows are occupied by construction. -/
noncomputable section
namespace MonsterRoute.RowSum.Ground
open VOA VOA.VertexOperatorAlgebra Module Seeds Fractional.Column
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {N : ℕ} [NeZero N] {M : ZMod N → LWModule W} (P : Ground M)
    (large : 1<N) (ir : ∀ i, (M i).IsIrreducibleLW)

def blocks (M : ZMod N → LWModule W) : Blocks (ZMod N) (Space M) where
  p i := (put M i).comp (get M i)
  total := RowSum.total M
  same i x := congrArg (put M i) (RowSum.same M i (x i))
  other i j ne x := (congrArg (put M i) (off M ne (x j))).trans (map_zero _)

theorem inside (i : ZMod N) (x : (M i).carrier) : (blocks M).In i (put M i x) :=
  congrArg (put M i) (RowSum.same M i x)

omit [NeZero N] in
theorem vac_ne : P.vac ≠ 0 := by
  intro e
  have h : P.base W.vacuum = 0 := (RowSum.same _ _ _).symm.trans (congrFun e 0)
  exact P.live (P.base.injective (h.trans (map_zero _).symm))

def rows : Rows P.stress N where
  toBlocks := blocks M
  size := large
  live := P.vac_ne
  unit := inside _ _
  tv := by
    change (weak M).act W.conformalVector 0 (put M 0 (P.base W.vacuum)) = 0
    rw [act_put,← P.act,W.smul_vacuum_zero,map_zero,map_zero]
  pair := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact Moonshine.VnatBlock.local_YM (weak M) u v
  field := by
    rintro _ ⟨u,rfl⟩ x
    obtain ⟨k,h⟩ := (weak M).truncation u x
    refine ⟨-k,fun i hi => ?_⟩
    simpa [mode_apply] using h (-i-1) (by omega)
  create := by
    rintro _ ⟨u,rfl⟩ k neg
    rw [P.create,W.smul_vacuum_nonneg _ (by omega),map_zero,map_zero]
  cov := by
    rintro _ ⟨u,rfl⟩
    exact Moonshine.VnatBlock.dCovariant_YM (weak M) u
  neutral := by
    rintro _ ⟨u,rfl⟩ i x hx k
    change put M i (x i) = x at hx
    change (blocks M).In i ((weak M).act u k x)
    rw [← hx,act_put]
    exact inside _ _
  simple := by
    rintro i S st ⟨x,h,m,n⟩ y t
    change put M i (x i) = x at h
    change put M i (y i) = y at t
    let U := S.comap (put M i)
    have inv : ∀ u k z, z ∈ U → (M i).isMod.act u k z ∈ U := by
      intro u k z q
      change put M i _ ∈ S
      rw [← act_put]
      exact st _ ⟨u,rfl⟩ k _ (inside i z) q
    have e : U = ⊤ := ((ir i).2 ⟨U,fun u k _ => inv u k _⟩).resolve_left (by
      intro z
      have a : x i ∈ U := show put M i (x i) ∈ S from h.symm ▸ m
      have b : x i = 0 := z.le a
      exact n (h.symm.trans (by rw [b,map_zero])))
    exact t ▸ (show put M i (y i) ∈ S from e.ge trivial)

def old : Old P.stress W where
  M := weak M
  w := rfl
  q := P.base.symm.toLinearMap.comp (get M 0)
  unit := (congrArg P.base.symm (RowSum.same _ _ _)).trans (P.base.symm_apply_apply _)
  act := by
    intro u k x
    change P.base.symm ((M 0).isMod.act u k (x 0)) = W.smul u k (P.base.symm (x 0))
    rw [LinearEquiv.symm_apply_eq,P.act,LinearEquiv.apply_symm_apply]

def embeddings (i : ZMod N) : Seeds.Embedding (P.rows large ir) P.old i (M i) where
  j := put M i
  q := get M i
  left := RowSum.same M i
  right _ := rfl
  act _ _ _ := rfl
  put u k x := (act_put M u k i x).symm

theorem supplied : P.old.Base (P.rows large ir) :=
  ⟨P.live,fun _ h => h,fun u k _ h => (P.rows large ir).neutral _ ⟨u,rfl⟩ _ _ h k⟩

#print axioms embeddings
#print axioms supplied
end MonsterRoute.RowSum.Ground
