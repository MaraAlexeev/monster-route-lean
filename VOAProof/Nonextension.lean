import BranchDetection
import LambertRotation
import GeneratorTest
import ChargedCopies

/-! In an ordinary algebra the analogous matrix coefficient has integral
branch. This prevents an identification of sectors from extending across
the old algebra. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Heat.Twining
def plain (V : VertexOperatorAlgebra A) (x : A) (f : A →ₗ[ℂ] ℂ) (u v : A) (p t : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => f (V.smul (V.smul u (p-n) v) (t+n) x)

theorem integral_branch (x : A) (f : A →ₗ[ℂ] ℂ) (u v : A)
    (p t : ℤ) (cut : ∀ i > p, V.smul u i v = 0) :
    ∃ k : ℤ, ∃ m, stops (shift (k:ℂ) * plain (V := V) x f u v p t) m := by
  obtain ⟨k,hk⟩ := V.toPreVertexAlgebra.smul_eventually_zero u x
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero v x
  refine ⟨k,(b+k-t).toNat,?_⟩
  intro n hn
  let q := t+n-k
  have h := V.jacobi u v x (p-n) k q
  rw [finsum_eq_zero_of_forall_eq_zero,
    finsum_eq_sum_of_support_subset _ (s := (range (n+1)).image (fun i : ℕ => (i:ℤ)))] at h
  · rw [sum_image (by exact Int.ofNat_injective.injOn)] at h
    have z := congrArg f h.symm
    rw [map_sum,map_zero] at z
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => coeff i (shift (k:ℂ)) * coeff l (plain (V := V) x f u v p t))]
    refine Eq.trans (sum_congr rfl ?_) z
    intro i hi
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [shift,plain,coeff_mk,coeff_mk,map_smul,smul_eq_mul,Nat.cast_sub le,binomial_int]
    rw [show p-((n:ℤ)-i) = p-n+i by ring,show t+((n:ℤ)-i) = k+q-i by unfold q; ring]
  · intro i hi
    rw [Function.mem_support] at hi
    by_cases a : i < 0
    · exact (hi (by rw [cbz_apply_neg _ a,zero_smul])).elim
    by_cases c : (n:ℤ) < i
    · exact (hi (by rw [cut _ (by omega),V.smul_zero_left,smul_zero])).elim
    exact mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩
  · intro i
    by_cases a : i < 0
    · rw [cbz_apply_neg _ a,mul_zero,zero_smul]
    rw [hk _ (by omega),hb _ (by unfold q; omega),V.smul_zero_right,V.smul_zero_right,
      smul_zero,sub_zero,smul_zero]

#print axioms integral_branch
end MonsterRoute.Branches
end

/-! A compatible placement of a twisted sector must change the way
the fixed algebra sits in its ambient theory. Indeed its embedding
cannot extend to any embedding of the original algebra. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Products Canonical
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}

theorem ordinary_phase (pn : 0 < N) (J : Inclusion V W)
    (x : M) (y : B) (f : M →ₗ[ℂ] ℂ) (d : B →ₗ[ℂ] ℂ)
    {a : ℕ} {u : A} (hu : u ∈ g.twistedEigenspace N a) (v : A)
    (eq : ∀ w, g w = w → ∀ l : ℤ, f (T.YM w (l*N) x) = d (W.smul (J.f w) l y))
    (fixed : ∀ m, g (V.smul u m v) = V.smul u m v)
    (m : ℤ) (ne : f (T.YM (V.smul u m v) (-(N:ℤ)) x) ≠ 0) :
    Fractional.root N ^ a = 1 := by
  obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let p := max r m
  have cut : ∀ i > p, V.smul u i v = 0 := fun i hi => hr i (by unfold p at hi; omega)
  let t := m-p-1
  have nz := read_ne T x f u v m p (by unfold p; omega) ne
  have same : read T x f u v p t = plain W y d (J.f u) (J.f v) p t := by
    ext i
    rw [read,plain,coeff_mk,coeff_mk,eq _ (fixed _),J.hom.map_smul]
  obtain ⟨k,hk,P₁⟩ := clears T pn hu x f v p t cut
  obtain ⟨l,P₂⟩ := integral_branch (V := W) y d (J.f u) (J.f v) p t
    (fun i hi => by rw [← J.hom.map_smul,cut i hi,map_zero])
  rw [← same] at P₂
  obtain ⟨b,h⟩ := distinct nz P₁ P₂
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have e := phase_equal (a := a) (b := 0) (l := l*N) pn hk (by simp)
    ⟨b,by push_cast; rw [mul_div_cancel_right₀ _ nn]; exact h⟩
  simpa using e

theorem ordinary_forces_identity (simple : V.IsSimple) (pn : 0 < N) (per : g^N = 1)
    (J : Inclusion V W) (x : M) (y : B) (f : M →ₗ[ℂ] ℂ) (d : B →ₗ[ℂ] ℂ) (nz : f x ≠ 0)
    (eq : ∀ w, g w = w → ∀ l : ℤ, f (T.YM w (l*N) x) = d (W.smul (J.f w) l y)) :
    g = 1 := by
  have pr := Fractional.primitive pn
  let _ : NeZero N := ⟨pn.ne'⟩
  have top : part g 1 = ⊤ := by
    apply phases pn pr per
    intro r v hv
    by_cases zero : v = 0
    · rw [zero]; exact Submodule.zero_mem _
    let b := Fractional.root N ^ r
    have nb : b ≠ 0 := pow_ne_zero _ (pr.ne_zero pn.ne')
    have rb : b^N = 1 := by
      unfold b
      rw [pow_right_comm,pr.pow_eq_one,one_pow]
    obtain ⟨s,_,hs⟩ := pr.eq_pow_of_pow_eq_one (show (b⁻¹)^N = 1 by rw [inv_pow,rb,inv_one])
    obtain ⟨u,hu,fix,m,nonzero⟩ := probe T simple pn per x f nz nb rb hv zero
    have ph : u ∈ g.twistedEigenspace N s := by rwa [← Fractional.phase_eq,hs]
    have e := ordinary_phase T pn J x y f d ph v eq fix m nonzero
    rw [hs,inv_eq_one] at e
    rw [← e]
    exact hv
  exact Aut.ext (LinearEquiv.ext fun u => fixed.mp (by rw [top]; trivial))

/-- No placement of the first twisted sector extends across the source. -/
theorem placement_does_not_extend (simple : V.IsSimple) (pn : 0 < N)
    (per : g^N = 1) (ne : g ≠ 1) (e : ExtendsFixed g W) (q : M →ₗ[ℂ] B) (x : M)
    (live : q x ≠ 0)
    (act : ∀ u i, q (firstModes T u i x) = W.smul (e.f u) i (q x)) :
    ¬ ∃ J : Inclusion V W, ∀ u : (orbifold (Subgroup.zpowers g)).carrier, J.f u.val = e.f u := by
  rintro ⟨J,h⟩
  obtain ⟨d,a⟩ := Module.Projective.exists_dual_eq_one ℂ live
  apply ne
  refine ordinary_forces_identity T simple pn per J x (q x) (d.comp q) d (by simp [a]) ?_
  intro w hw i
  let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨w,fixed_mem g hw⟩
  rw [LinearMap.comp_apply,mul_comm i,show J.f w = e.f u from h u,← act]
  rfl

/-- This applies directly to every move, independent of any recognition. -/
theorem move_does_not_extend (simple : V.IsSimple) {e : ExtendsFixed g W}
    (cy : Cyclic N e) : ¬ ∃ J : Inclusion V W, ∀ u : (orbifold (Subgroup.zpowers g)).carrier, J.f u.val = e.f u := by
  rintro ⟨J,h⟩
  obtain ⟨p,ord,z,a,_,_,_,sec⟩ := cy
  have t := sec 1 (by decide) p
  unfold Sector at t
  simp only [pow_one] at t
  obtain ⟨M,ad,mo,T,q,_,_,act,_,_,⟨y,_,live⟩,_⟩ := t
  obtain ⟨f,b⟩ := Module.Projective.exists_dual_eq_one ℂ live
  have eq : g = 1 := by
    refine ordinary_forces_identity T simple (by omega) (show g^N = 1 by rw [← ord,pow_orderOf_eq_one])
      J (q y) y f (f.comp q) (by rw [b]; exact one_ne_zero) ?_
    intro w hw i
    let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨w,fixed_mem g hw⟩
    rw [LinearMap.comp_apply,mul_comm i,show J.f w = e.f u from h u,act]
  rw [eq,orderOf_one] at ord
  omega

#print axioms placement_does_not_extend
#print axioms move_does_not_extend
end MonsterRoute.Branches
end

/-! The reflection on the neutral algebra is necessarily a symmetry
that the original ambient algebra cannot induce. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Products Canonical Reflection
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
  {r : Roots W} {D : Neutral r (fixedTheory g)} {a : ℂ}

theorem reflection_does_not_extend (simple : V.IsSimple) (pn : 0 < N) (per : g^N = 1)
    (ne : g ≠ 1) (C : Sectors D (original g) a (firstModes T) (integral T)) :
    ¬ ∃ J : Inclusion V V, ∀ u : (orbifold (Subgroup.zpowers g)).carrier,
        J.f u.val = (D.act u).val := by
  let q := C.back.comp (r.flip.toLinearEquiv.toLinearMap.comp C.twisted)
  obtain ⟨x,hx,nz⟩ := C.live
  have peak := (r.peak_flip 1 C.charge _).mpr (C.peak x hx)
  have phase : q x ∈ part g a := C.phase _ peak
  have recover : C.ordinary (q x) = r.flip (C.twisted x) := C.right _ peak
  have live : q x ≠ 0 := by
    intro h
    apply nz
    apply r.flip.toLinearEquiv.injective
    change r.flip (C.twisted x) = r.flip 0
    rw [← recover,h,map_zero,map_zero]
  apply placement_does_not_extend T simple pn per ne (adjusted D (original g)).j q x live
  intro u i
  change q _ = V.smul ((original g).j.f (D.act u)) i (q x)
  have hy : V.smul ((original g).j.f (D.act u)) i (q x) ∈ part g a := by
    rw [Products.mem,g.map_smul',(original g).fx,Products.mem.mp phase,V.smul_smul_right]
  rw [← C.left _ hy,C.action _ _ _ phase,recover,D.intertwine,
    ← r.flip.map_smul',← C.fields u i x hx]
  rfl

#print axioms reflection_does_not_extend
end MonsterRoute.Branches
end
