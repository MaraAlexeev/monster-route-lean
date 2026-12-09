import PrimePhaseSimple
import HorizontalOperator
import FaithfulVector
import VOA.Modules.LogTensorOrdinary

/-! Actual horizontal fields read neighbors among the ordinary
simple modules of any fixed copy. Their fractional support determines
the monodromy grade, with the project's negative phase convention. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.LogTensor Products Products.Clifford Fractional Module PowerSectors.Desc
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n i : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {s : Sample (g^i) n}
    {L : Label n → LWModule U.V} {P : GroundLift s}

theorem GroundLift.Read.respects {b : ℂ} {M : LWModule U.V} (R : P.Read I b M) :
    Channels.Respects M.isMod (restricted I s) R.f.val := by
  intro u k v
  rw [restricted_apply]
  exact intoTwist.act _ _ _ _

theorem horizontal_action (I : FixedCopy U.V g) (s : Sample (g^i) n) (per : g^n = 1) :
    IsIntertwiningOperator (Products.Clifford.restrict I.j (adjointModule X.V))
      (restricted I s) (restricted I s) (horizontal s) := by
  let pos := NeZero.pos n
  let J := ordEquiv (fixedSource g) (fixedRow s pos) (fixedRow s pos) (horizontalIO s pos per)
  have h : IsIntertwiningOperator (fixedSource g) (fixedRow s pos) (fixedRow s pos)
      (horizontal s) := J.property
  refine ⟨h.truncation,?_,?_⟩
  · intro v q
    have e : (Products.Clifford.restrict I.j (adjointModule X.V)).Lm1 v = (fixedSource g).Lm1 v := by
      change X.V.smul (I.j.f U.V.conformalVector) 0 v = X.V.smul X.V.conformalVector 0 v
      rw [I.j.conformal]
    rw [e]
    exact h.L_neg_one _ _
  · intro u
    have eq : mode ((Products.Clifford.restrict I.j (adjointModule X.V)).YM u) =
        mode ((fixedSource g).YM ((fixedIn I).f u)) := by
      change mode (X.V.Y (I.j.f u)) = mode (X.V.Y ((fixedIn I).f u).val)
      rw [fixedIn_apply]
    simp only [eq]
    exact h.jacobi ((fixedIn I).f u)

structure SourceCover (I : FixedCopy U.V g) (L : Label n → LWModule U.V) where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)
  src : Presentation U X L (H n n)
  base : ∀ u, src.j.f u = I.j.f u
  phase : ∀ j x, g (src.put j x) = Fractional.root n ^ j.val.2.val • src.put j x

structure SourceList (I : FixedCopy U.V g) (L : Label n → LWModule U.V) extends SourceCover I L where
  dis : Distinct U L

def oldIndex (j : ZMod n) : H n n := ⟨(0,j),source.mpr rfl⟩

/-- A nonzero action of the old phase j from any occupied phase. -/
theorem GroundLift.advance (P : GroundLift s) (hx : Good X) (per : g^n = 1)
    (A : SourceCover I L) {x} {b : ℂ} (nb : b ≠ 0) (R : P.Read I b (L x)) (j : ZMod n) :
    ∃ y, Nonempty (P.Read I (Fractional.root n ^ j.val * b) (L y)) ∧
      (∃ J : ↥(intertwiningSpace (L (0,j)).isMod (L x).isMod (L y).isMod), J ≠ 0) ∧
      ∃ k : ℤ, (L y).h = (L (0,j)).h + (L x).h + (i:ℂ)*j.val/n + k := by
  let a := oldIndex j
  obtain ⟨u,_,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L a.val).realized
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  have pos := NeZero.pos n
  have pow : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  obtain ⟨m,nz⟩ := faithful_vector s.twist pos pow hx.2.1.simple
    (show R.f.val v ≠ 0 from fun z => nv (R.inj (z.trans (map_zero _).symm)))
    (show A.src.put a u ≠ 0 from fun z => nu (A.src.inj a (z.trans (map_zero _).symm)))
  have move (t k w) : P.r (s.twist.YM (A.src.put a t) k (R.f.val w)) =
      (Fractional.root n ^ j.val * b) • s.twist.YM (A.src.put a t) k (R.f.val w) := by
    rw [P.act,A.phase,map_smul,Pi.smul_apply,LinearMap.smul_apply,(R.range _).mp ⟨w,rfl⟩,
      map_smul,smul_smul]
    rfl
  obtain ⟨y,⟨B⟩⟩ := P.read I per A.full
    (mul_ne_zero (pow_ne_zero j.val ((primitive pos).ne_zero pos.ne')) nb) ⟨_,nz,move u m v⟩
  have old : Channels.Respects (L (0,j)).isMod (Products.Clifford.restrict I.j (adjointModule X.V))
      (A.src.put a) := by
    intro z k w
    exact (A.src.act a z k w).trans (by rw [A.base];rfl)
  obtain ⟨J,eq⟩ := Channels.restrict_arrow (horizontal_action I s per) old R.respects B.respects B.inj
    (by
      intro q t w
      by_cases e : ∃ k : ℤ, q = (k:ℂ)/n
      · obtain ⟨k,rfl⟩ := e
        rw [on_grid pos]
        exact (B.range _).mpr (move t k w)
      rw [horizontal,dite_eq_right e]
      exact zero_mem _)
  have ne : J.val ((m:ℂ)/n) u v ≠ 0 := by
    intro z
    have t := eq ((m:ℂ)/n) u v
    rw [z,map_zero,on_grid pos] at t
    exact nz t.symm
  refine ⟨y,⟨B⟩,⟨J,fun z => ne (by rw [z];rfl)⟩,?_⟩
  obtain ⟨d,hd⟩ : (m:ℂ)/n ∈ Set.range
      (fun k : ℤ => (L (0,j)).h + (L x).h - (L y).h - k - 1) :=
    Classical.byContradiction fun t => ne (Channels.weight_coset J.property _ t u v)
  have ph : A.src.put a u ∈ (g^i).twistedEigenspace n (j.val*i) := by
    rw [← phase_eq,pow_mul]
    exact Products.mem.mpr (Products.power (Products.mem.mpr (A.phase a u)) i)
  have dv : (n:ℤ) ∣ m+(j.val*i:ℕ) := Int.dvd_iff_emod_eq_zero.mpr
    (Classical.byContradiction fun t => nz (by rw [s.twist.support _ _ ph _ t,LinearMap.zero_apply]))
  obtain ⟨l,hl⟩ := dv
  have e := congrArg (fun v : ℤ => (v:ℂ)) hl
  push_cast at e
  refine ⟨-l-d-1,?_⟩
  push_cast
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  field_simp at hd ⊢
  linear_combination -hd - e

/-- A nonzero action of the old phase j from the lifted phase one. -/
theorem GroundLift.link (P : GroundLift s) (hx : Good X) (per : g^n = 1)
    (A : SourceCover I L) {x} (R : P.Read I 1 (L x)) (j : ZMod n) :
    ∃ y, Nonempty (P.Read I (Fractional.root n ^ j.val) (L y)) ∧
      (∃ J : ↥(intertwiningSpace (L (0,j)).isMod (L x).isMod (L y).isMod), J ≠ 0) ∧
      ∃ k : ℤ, (L y).h = (L (0,j)).h + (L x).h + (i:ℂ)*j.val/n + k := by
  simpa only [mul_one] using P.advance hx per A one_ne_zero R j

#print axioms GroundLift.advance
#print axioms horizontal_action
#print axioms GroundLift.link
end MonsterRoute.Canonical.Subdivision
