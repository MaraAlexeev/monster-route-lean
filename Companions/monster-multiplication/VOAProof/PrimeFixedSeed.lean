import PrimeImplementer
import TwistSeparation
import ChargedCopies

/-! Average the single-mode span from a normalized seed. This identifies
the entire fixed space, including imprimitive rows, and proves the period. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional Module
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X F : Obj} {g : Aut X.V} {n i : ℕ}

theorem single_span {t : Aut X.V} (s : Sample t n) (pn : 0 < n) (per : t^n = 1)
    {x : s.carrier} (nx : x ≠ 0) (S : Submodule ℂ s.carrier)
    (h : ∀ u k, s.twist.YM u k x ∈ S) (y) : y ∈ S := by
  let D : Unit → Sample t n := fun _ => s
  let b : Tuple D := fun _ => x
  obtain ⟨v,m,e⟩ := coordinate D (Fractional.span D b)
    (fun u k _ hy => stable D pn per b u k hy) () b (initial D b) nx y
  let π : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj ()
  have sub : Fractional.span D b ≤ S.comap π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,rfl⟩
    exact h u k
  exact e ▸ (show v () ∈ S from sub m)

theorem fixed_seed (I : FixedCopy F.V g) (s : Sample (g^i) n) (pn : 0 < n) (per : g^n = 1)
    (r : End ℂ s.carrier)
    (act : ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x))
    {M : LWModule F.V} (f : intoTwist I s M) (inj : Function.Injective f.val)
    (fix : ∀ v, r (f.val v) = f.val v) :
    r^n = 1 ∧ ∀ x, x ∈ LinearMap.range f.val ↔ r x = x := by
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.realized
  let x := f.val v
  have nx : x ≠ 0 := fun z => nv (inj (z.trans (map_zero _).symm))
  have p : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  have pow (m : ℕ) (u k) : (r^m) (s.twist.YM u k x) = s.twist.YM ((g^m) u) k x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ' g,End.mul_apply,ih,act,Aut.mul_apply,show r x = x from fix v]
  let A : End ℂ s.carrier := (n:ℂ)⁻¹ • ∑ j ∈ Finset.range n, r^j
  have project (u k) : A (s.twist.YM u k x) = s.twist.YM (avg g n 1 u) k x := by
    simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,pow,avg_val,one_pow,inv_one,one_smul,
      map_smul,map_sum,Pi.smul_apply,Finset.sum_apply]
  have into (u k) (h : g u = u) : s.twist.YM u k x ∈ LinearMap.range f.val := by
    by_cases d : (n:ℤ) ∣ k
    · obtain ⟨a,rfl⟩ := d
      obtain ⟨w,rfl⟩ := (I.range _).mp h
      exact ⟨_,intoTwist.act f w a v⟩
    have ph : u ∈ (g^i).twistedEigenspace n 0 := by
      rw [← Fractional.phase_eq,pow_zero]
      exact fixed.mpr (aut_fixed_power h i)
    rw [s.twist.support _ _ ph k (fun e => d (Int.dvd_iff_emod_eq_zero.mpr (by simpa only [Nat.cast_zero,add_zero] using e))),LinearMap.zero_apply]
    exact zero_mem _
  constructor
  · apply LinearMap.ext
    intro y
    exact End.mem_eigenspace_iff.mp
      (single_span s pn p nx ((r^n).eigenspace 1) (fun u k =>
        End.mem_eigenspace_iff.mpr (by rw [pow,per,one_smul];rfl)) y) |>.trans (one_smul ℂ y)
  intro y
  refine ⟨fun ⟨z,e⟩ => e ▸ fix z,fun h => ?_⟩
  have a : A y = y := by
    have z (m : ℕ) : (r^m) y = y := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',End.mul_apply,ih,h]
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,z,Finset.sum_const,Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]
  rw [← a]
  exact single_span s pn p nx ((LinearMap.range f.val).comap A)
    (fun u k => show A (s.twist.YM u k x) ∈ LinearMap.range f.val from
      (project u k).symm ▸ into _ _ (fixed.mp (avg_mem per one_ne_zero (one_pow n) u))) y

/-- A single simple copy, with no lift data and no multiplicity condition. -/
theorem lift_of_occurrence (hx : Good X) (pn : 0 < n) (per : g^n = 1)
    (s : Sample (g^i) n) (M : LWModule (fixedTheory g)) (ir : M.isMod.IsIrreducible)
    (live : ∃ f : intoTwist (F:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) s M, f ≠ 0) :
    Nonempty (LiftRow X g n i M) := by
  obtain ⟨r,f,inj,act,fix⟩ := normalized (F:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) s M hx pn per ir live
  obtain ⟨p,h⟩ := fixed_seed (F:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) s pn per r act f inj fix
  exact ⟨⟨s,r,p,act,f.val,inj,f.property,h⟩⟩

#print axioms fixed_seed
#print axioms lift_of_occurrence
end MonsterRoute.Canonical.Subdivision
