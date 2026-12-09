import PrimeOverlap
import PrimeSpectrum

/-! Match the independent-box construction to the ordinary hypotheses
used by the mirror and current arguments. The same classification and
residue data give separation, positivity and the integral-label test. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products
open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}
    {S : AddSubgroup (Label n)}

structure Ordinary (U : Obj) (L : Label n → LWModule U.V) : Prop where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)
  faithful : ∀ x y, LWModule.Iso U.V (L x) (L y) → x = y
  residue : ∀ x w, (L x).isMod.weight w ≠ ⊥ → ∃ k : ℤ, w = ((x.1*x.2).val:ℂ)/n + k
  positive : ∀ x, (L x).h.re ≤ 0 → x = 0

omit [NeZero n] in
theorem Ordinary.dis (h : Ordinary U L) : Distinct U L := by
  intro i j f act live
  obtain ⟨x,nx⟩ := live
  let K : WeakModule.Submodule' (L i).isMod.toWeakModule :=
    { carrier := LinearMap.ker f
      act_mem := by
        intro u k v hv
        exact (act u k v).trans (by rw [show f v = 0 from hv,map_zero]) }
  let R : WeakModule.Submodule' (L j).isMod.toWeakModule :=
    { carrier := LinearMap.range f
      act_mem := by rintro u k _ ⟨v,rfl⟩;exact ⟨_,act u k v⟩ }
  have inj := LinearMap.ker_eq_bot.mp (show LinearMap.ker f = ⊥ from
    ((h.simple i).2 K).resolve_right (fun e => nx (e.ge trivial)))
  have sur := LinearMap.range_eq_top.mp (show LinearMap.range f = ⊤ from
    ((h.simple j).2 R).resolve_left (fun e => nx (e.le (show f x ∈ R.carrier from ⟨x,rfl⟩))))
  exact h.faithful _ _ ⟨⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,act⟩⟩

theorem Ordinary.complete (h : Ordinary U L) : Complete U L := by
  intro M ir
  obtain ⟨x,e⟩ := h.full M ir
  refine ⟨x,e,fun k live => ?_⟩
  obtain ⟨b,hb⟩ := h.residue x _ live
  have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have t := (eq_div_iff nz).mp (sub_eq_iff_eq_add.mpr hb)
  have z : (k-b)*(n:ℤ) = ((x.1*x.2).val:ℤ) := by exact_mod_cast t
  simpa using (congrArg (fun a : ℤ => (a:ZMod n)) z).symm

theorem Copy.neutral (A : Copy U X L S) :
    ∃ f : (L 0).carrier ≃ₗ[ℂ] U.A, ∀ u k v,
      f (mode ((L 0).isMod.YM u) k v) = U.V.smul u k (f v) := by
  let f := (LinearEquiv.ofInjective A.j.f A.j.inj).symm.toLinearMap.comp
    ((A.put 0).codRestrict _ fun v => (A.base _).mp (A.into 0 v))
  have eq (v) : A.j.f (f v) = A.put 0 v :=
    congrArg Subtype.val ((LinearEquiv.ofInjective A.j.f A.j.inj).apply_symm_apply
      ⟨_,(A.base _).mp (A.into 0 v)⟩)
  have inj : Function.Injective f := fun _ _ e => A.injective 0 (by rw [← eq,← eq,e])
  have sur : Function.Surjective f := by
    intro u
    exact ⟨A.get 0 (A.j.f u),A.j.inj ((eq _).trans ((A.right _ _).trans
      ((A.base _).mpr ⟨u,rfl⟩)))⟩
  refine ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,fun u k v => A.j.inj ?_⟩
  change A.j.f (f _) = A.j.f (U.V.smul u k (f v))
  rw [eq,A.j.hom.map_smul,eq]
  exact A.act 0 _ _ _

theorem Ordinary.base_positive (h : Ordinary U L) (A : Copy U X L S) : Positive U := by
  intro M ir low
  obtain ⟨x,⟨e⟩⟩ := h.full M ir
  have eq := h.positive x (by rw [← LWModule.h_eq_of_iso U.V (P:=M) (Q:=L x) e];exact low)
  subst x
  obtain ⟨f,hf⟩ := A.neutral
  exact ⟨e.toLinearEquiv.trans f,fun u k v =>
    (congrArg f (e.intertwine_mode u k v)).trans (hf _ _ _)⟩

#print axioms Ordinary.dis
#print axioms Ordinary.complete
#print axioms Ordinary.base_positive
end MonsterRoute.Canonical.Subdivision
