import PrimeLists
import Transport
import FixedPowerModule
import VOA.Modularity.LowestWeightExistence

/-! On an arbitrary actual sample, diagonalize a generator implementer
on the bottom. Every nonzero phase is an ordinary simple over any
specified fixed copy. This does not use rationality of the fixed copy. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Products.Clifford Fractional Module PowerSectors.Desc
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n i : ℕ} [NeZero n]
    (I : FixedCopy U.V g) (s : Sample (g^i) n)

def fixedIn : Inclusion U.V (fixedTheory g) :=
  (MonsterRoute.Reflection.original g).j.factor I.j
    (fun u => ((MonsterRoute.Reflection.original g).range _).mp (I.fx u))

theorem fixedIn_apply (u) : ((fixedIn I).f u).val = I.j.f u :=
  (MonsterRoute.Reflection.original g).j.factor_apply I.j
    (fun u => ((MonsterRoute.Reflection.original g).range _).mp (I.fx u)) u

def restricted : OrdVModule U.V s.carrier :=
  Products.Clifford.restrict (fixedIn I) (fixedRow s (NeZero.pos n))

theorem restricted_apply (u k) :
    mode ((restricted I s).YM u) k = s.twist.YM (I.j.f u) ((n:ℤ)*k) := by
  change mode (restrictedY s ((fixedIn I).f u)) k = _
  rw [restricted_mode,fixedIn_apply,mul_comm]

structure GroundLift where
  r : End ℂ s.carrier
  act : ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x)
  v : s.carrier
  nz : v ≠ 0
  mem : v ∈ s.twist.weight s.w
  fix : r v = v

theorem ground_lift (hx : Good X) (per : g^n = 1) : Nonempty (GroundLift s) := by
  obtain ⟨a,inj,act⟩ := implementer s hx (NeZero.pos n) per
  let B := s.twist.weight s.w
  have closed : ∀ x ∈ B, a x ∈ B := by
    intro x h
    rw [weight_iff]
    have eq := act X.V.conformalVector n x
    rw [g.map_omega,s.twist.L0_weight _ _ h,map_smul] at eq
    exact eq.symm
  let t : End ℂ B := a.restrict closed
  let _ : Nontrivial B := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => s.ne (h.le s.mem))
  let _ := s.twist.finrank s.w
  obtain ⟨c,h⟩ := t.exists_eigenvalue
  obtain ⟨x,m,nx⟩ := h.exists_hasEigenvector
  have nz : x.val ≠ 0 := fun z => nx (Subtype.ext z)
  have e : a x.val = c • x.val := congrArg Subtype.val (End.mem_eigenspace_iff.mp m)
  have nc : c ≠ 0 := fun z => nz (inj (by rw [e,z,zero_smul,map_zero]))
  exact ⟨⟨c⁻¹ • a,fun u k y => by simp only [LinearMap.smul_apply,act,map_smul],
    x.val,nz,x.property,by rw [LinearMap.smul_apply,e,inv_smul_smul₀ nc]⟩⟩

variable {s} (P : GroundLift s) {b : ℂ}

/-- Averaging around a nonzero phase vector removes every moving
insertion. The remaining integral fixed modes span that phase. -/
theorem GroundLift.span (per : g^n = 1) (nb : b ≠ 0)
    {x : s.carrier} (nx : x ≠ 0) (ex : P.r x = b • x)
    (T : Submodule ℂ s.carrier)
    (closed : ∀ u k, mode ((restricted I s).YM u) k x ∈ T)
    (y) (ey : P.r y = b • y) : y ∈ T := by
  let r := b⁻¹ • P.r
  have fix (u) (h : P.r u = b • u) : r u = u := by
    rw [show r = b⁻¹ • P.r from rfl,LinearMap.smul_apply,h,inv_smul_smul₀ nb]
  have act (u k v) : r (s.twist.YM u k v) = s.twist.YM (g u) k (r v) := by
    simp only [r,LinearMap.smul_apply,P.act,map_smul]
  have pow (m : ℕ) (u k) : (r^m) (s.twist.YM u k x) = s.twist.YM ((g^m) u) k x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ' g,End.mul_apply,ih,act,Aut.mul_apply,fix _ ex]
  let A : End ℂ s.carrier := (n:ℂ)⁻¹ • ∑ j ∈ Finset.range n, r^j
  have project (u k) : A (s.twist.YM u k x) = s.twist.YM (avg g n 1 u) k x := by
    simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,pow,avg_val,one_pow,inv_one,one_smul,
      map_smul,map_sum,Pi.smul_apply,Finset.sum_apply]
  have into (u k) (h : g u = u) : s.twist.YM u k x ∈ T := by
    by_cases d : (n:ℤ) ∣ k
    · obtain ⟨a,rfl⟩ := d
      obtain ⟨w,rfl⟩ := (I.range _).mp h
      exact restricted_apply I s w a ▸ closed w a
    have ph : u ∈ (g^i).twistedEigenspace n 0 := by
      rw [← Fractional.phase_eq,pow_zero]
      exact fixed.mpr (aut_fixed_power h i)
    rw [s.twist.support _ _ ph k (fun e => d (Int.dvd_iff_emod_eq_zero.mpr
      (by simpa only [Nat.cast_zero,add_zero] using e))),LinearMap.zero_apply]
    exact zero_mem _
  have a : A y = y := by
    have z (m : ℕ) : (r^m) y = y := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',End.mul_apply,ih,fix _ ey]
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,z,Finset.sum_const,Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]
  have p : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  rw [← a]
  exact single_span s (NeZero.pos n) p nx (T.comap A)
    (fun u k => show A (s.twist.YM u k x) ∈ T from
      (project u k).symm ▸ into _ _ (fixed.mp (avg_mem per one_ne_zero (one_pow n) u))) y


def GroundLift.space (b : ℂ) : WeakModule.Submodule' (restricted I s).toWeakModule where
  carrier := P.r.eigenspace b
  act_mem := by
    intro u k x h
    change mode ((restricted I s).YM u) k x ∈ P.r.eigenspace b
    rw [restricted_apply,End.mem_eigenspace_iff,P.act,I.fx,End.mem_eigenspace_iff.mp h,map_smul]

theorem GroundLift.simple (per : g^n = 1) (nb : b ≠ 0)
    (live : ∃ x, x ≠ 0 ∧ P.r x = b • x) :
    ((restricted I s).submodule (P.space I b)).IsIrreducible := by
  let S := (P.space I b).carrier
  obtain ⟨x,nx,ex⟩ := live
  have ne : S ≠ ⊥ := fun e => nx (e.le (End.mem_eigenspace_iff.mpr ex))
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr ne,fun T => or_iff_not_imp_left.mpr fun nt => top_unique ?_⟩
  obtain ⟨w,m,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nt
  have n : w.val ≠ 0 := fun h => nw (Subtype.ext h)
  intro y _
  obtain ⟨v,h,e⟩ := P.span I per nb n (End.mem_eigenspace_iff.mp w.property)
    (T.carrier.map S.subtype) (fun u k => ⟨_,T.act_mem u k m,rfl⟩)
    y.val (End.mem_eigenspace_iff.mp y.property)
  exact (show v = y from Subtype.ext e) ▸ h

structure GroundLift.Read (b : ℂ) (M : LWModule U.V) where
  f : intoTwist I s M
  inj : Function.Injective f.val
  range : ∀ x, x ∈ LinearMap.range f.val ↔ P.r x = b • x

variable {L : Label n → LWModule U.V}

theorem GroundLift.read (per : g^n = 1)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x))
    (nb : b ≠ 0) (live : ∃ x, x ≠ 0 ∧ P.r x = b • x) :
    ∃ j, Nonempty (P.Read I b (L j)) := by
  let S := (P.space I b).carrier
  let M := (restricted I s).submodule (P.space I b)
  have ir : M.IsIrreducible := P.simple I per nb live
  obtain ⟨w,low,m⟩ := M.exists_isLowestWeight_of_irreducible ir
  let B : LWModule U.V := { carrier := S, isMod := M, h := w, isLow := low, realized := m }
  obtain ⟨j,⟨e⟩⟩ := full B ir
  let a := e.symm.toLinearEquiv
  let f : intoTwist I s (L j) := ⟨S.subtype.comp a.toLinearMap,by
    intro u k x
    rw [← restricted_apply I s u k]
    exact congrArg S.subtype (e.symm.intertwine_mode u k x)⟩
  refine ⟨j,⟨⟨f,S.subtype_injective.comp a.injective,fun x => ⟨?_,?_⟩⟩⟩⟩
  · rintro ⟨v,rfl⟩
    exact End.mem_eigenspace_iff.mp (a v).property
  · intro h
    obtain ⟨v,e⟩ := a.surjective (⟨x,End.mem_eigenspace_iff.mpr h⟩ : S)
    exact ⟨v,congrArg S.subtype e⟩

theorem GroundLift.bottom (per : g^n = 1)
    (full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)) :
    ∃ j, Nonempty (P.Read I 1 (L j)) ∧ s.w = (L j).h := by
  obtain ⟨j,⟨R⟩⟩ := P.read I per full one_ne_zero ⟨P.v,P.nz,by rw [P.fix,one_smul]⟩
  obtain ⟨v,hv⟩ := (R.range P.v).mpr (by rw [P.fix,one_smul])
  have weight : (L j).isMod.weight s.w ≠ ⊥ := by
    have t : v ∈ (L j).isMod.weight s.w := by
      apply eigenvector_mem_weight
      apply R.inj
      rw [intoTwist.act,I.j.conformal,Int.mul_one,map_smul,hv,s.twist.L0_weight _ _ P.mem]
    exact fun z => P.nz (hv.symm.trans (by rw [show v = 0 from z.le t,map_zero]))
  obtain ⟨k,hk⟩ := (L j).isLow _ weight
  obtain ⟨u,m,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L j).realized
  have le := s.low (L j).h (fun z => nu (R.inj
    ((z.le (intoTwist.grade R.f m)).trans (map_zero _).symm)))
  rw [hk,Complex.add_re,Complex.natCast_re] at le
  have z : k = 0 := by exact_mod_cast (show (k:ℝ) = 0 from by linarith [Nat.cast_nonneg (α:=ℝ) k])
  exact ⟨j,⟨R⟩,by simpa [z] using hk⟩

#print axioms ground_lift
#print axioms GroundLift.read
#print axioms GroundLift.bottom
end MonsterRoute.Canonical.Subdivision
