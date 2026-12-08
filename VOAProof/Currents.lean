import VOA.Core.ScreeningKernel
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A nonnilpotent current algebra forces infinitely many actual VOA automorphisms.
No holomorphicity, charge bound, or classification is assumed. -/
noncomputable section
namespace MonsterRoute
open VOA Module
variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- A nonzero adjoint weight forces nilpotence on a finite-dimensional space.
Otherwise successive powers give infinitely many distinct eigenvalues. -/
theorem raising_nil [FiniteDimensional ℂ A] (H E : End ℂ A) (c : ℂ) (hc : c ≠ 0)
    (he : H * E - E * H = c • E) : IsNilpotent E := by
  let D : End ℂ (End ℂ A) :=
    { toFun := fun x => H*x-x*H
      map_add' := by intros; simp only [mul_add,add_mul]; abel
      map_smul' := by intros; simp [smul_sub] }
  have powers (n : ℕ) : D (E^n) = ((n:ℂ)*c) • E^n := by
    change H*E^n-E^n*H = _
    induction n with
    | zero => simp
    | succ n ih =>
      change H*E^n-E^n*H = _ at ih
      calc
        _ = (H*E^n-E^n*H)*E + E^n*(H*E-E*H) := by rw [pow_succ]; noncomm_ring
        _ = _ := by
          rw [ih,he,smul_mul_assoc,mul_smul_comm,← add_smul,pow_succ,Nat.cast_succ,add_mul,one_mul]
  by_contra hn
  have inj : Function.Injective (fun n : ℕ => (n:ℂ)*c) := by
    intro i j eq
    exact_mod_cast mul_right_cancel₀ hc eq
  apply (Set.infinite_range_of_injective inj)
  apply D.finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := E^n)
    ⟨Module.End.mem_eigenspace_iff.mpr (powers n), fun h => hn ⟨n,h⟩⟩

theorem exists_weight [FiniteDimensional ℂ A] (D : End ℂ A) (hn : ¬ IsNilpotent D) :
    ∃ c : ℂ, c ≠ 0 ∧ D.HasEigenvalue c := by
  by_contra h
  have top : D.maxGenEigenspace 0 = ⊤ := by
    apply top_unique
    rw [← D.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun c => ?_
    by_cases z : c = 0
    · subst c; exact le_rfl
    · rw [D.maxGenEigenspace_eq]
      have b : D.genEigenspace c (D.maxGenEigenspaceIndex c : ℕ) = ⊥ := by
        by_contra ne
        exact h ⟨c,z,Module.End.hasEigenvalue_of_hasGenEigenvalue ne⟩
      rw [b]; exact bot_le
  rw [D.maxGenEigenspace_eq] at top
  apply hn
  refine ⟨D.maxGenEigenspaceIndex 0, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x ∈ D.genEigenspace 0 (D.maxGenEigenspaceIndex 0 : ℕ) := top.symm ▸ Submodule.mem_top
  simpa [Module.End.mem_genEigenspace_nat] using hx

variable (V : VertexOperatorAlgebra A)

def onGrade (h : V.grading 1) (j : ℤ) : End ℂ (V.grading j) :=
  (V.zeroMode h 1).restrict (fun _ hx => V.zeroMode_mem_grading h.property hx)

theorem root_locally_nil (h e : V.grading 1) (c : ℂ) (hc : c ≠ 0)
    (he : V.zeroMode h 1 e = c • (e:A)) : IsLocNilp (V.zeroMode e 1) := by
  let E := V.zeroMode e 1
  intro x
  have mem : x ∈ ⨆ j, V.grading j := by rw [V.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction V.grading (motive := fun y => ∃ n : ℕ, (E^n) y = 0)
    mem ?_ ⟨0,by simp⟩ ?_
  · intro j a ha
    have := V.finrank j
    have comm : onGrade V h j * onGrade V e j - onGrade V e j * onGrade V h j =
        c • onGrade V e j := by
      apply LinearMap.ext
      intro b
      apply Subtype.ext
      change V.smul h 0 (V.smul e 0 b) - V.smul e 0 (V.smul h 0 b) = c • V.smul e 0 b
      change V.smul h 0 e = _ at he
      rw [V.zeroMode_isDerivation,he,V.smul_smul_left]
    obtain ⟨n,hn⟩ := raising_nil _ _ c hc comm
    have cast (k : ℕ) : (((onGrade V e j)^k) ⟨a,ha⟩ : V.grading j).val = (E^k) a := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
        rfl
    exact ⟨n,by rw [← cast,hn]; rfl⟩
  · rintro a b ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max n m,by rw [map_add,pow_apply_eq_zero_of_le hn (le_max_left n m),
      pow_apply_eq_zero_of_le hm (le_max_right n m),add_zero]⟩

theorem scale_nil {D : End ℂ A} (hn : IsLocNilp D) (t : ℂ) : IsLocNilp (t • D) := by
  intro v
  obtain ⟨n,h⟩ := hn v
  exact ⟨n,by rw [smul_pow,LinearMap.smul_apply,h,smul_zero]⟩

theorem inner_line (e : V.grading 1) (hn : IsLocNilp (V.zeroMode e 1))
    (x : A) (hne : V.zeroMode e 1 x ≠ 0) (h2 : V.zeroMode e 1 (V.zeroMode e 1 x) = 0) :
    Infinite (Aut V) := by
  have scale (t : ℂ) : V.zeroMode (t • (e:A)) 1 = t • V.zeroMode e 1 := by
    ext y
    exact V.smul_smul_left t e 0 y
  have nil (t : ℂ) : IsLocNilp (V.zeroMode (t • (e:A)) 1) := by
    rw [scale]; exact scale_nil hn t
  have fixes (t : ℂ) : V.zeroMode (t • (e:A)) 1 V.conformalVector = 0 := by
    rw [← Screening.screening_eq_zeroMode]
    exact Screening.screening_conformalVector V ((V.grading 1).smul_mem t e.property)
  let f : ℂ → Aut V := fun t => VertexOperatorAlgebra.inner (t • e) (nil t) (fixes t)
  have act (t : ℂ) : f t x = x + t • V.zeroMode e 1 x := by
    change expFun (nil t) x = _
    have hh : ((V.zeroMode (t • (e:A)) 1)^2) x = 0 := by
      rw [scale,pow_two,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
          map_smul,h2,smul_zero,smul_zero]
    rw [expFun_eq_expSum (nil t) hh,expSum_succ,expSum_succ,expSum_zero_index,scale]
    simp
  apply Infinite.of_injective f
  intro s t h
  exact smul_left_injective ℂ hne (add_left_cancel ((act s).symm.trans
    ((congrArg (fun g : Aut V => g x) h).trans (act t))))

theorem finite_implies_nilpotent (fin : Finite (Aut V)) : LieRing.IsNilpotent (V.grading 1) := by
  have := V.finrank 1
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
  intro h
  by_contra hn
  obtain ⟨c,hc,hval⟩ := exists_weight _ hn
  obtain ⟨e,hv,ne⟩ := hval.exists_hasEigenvector
  have eq := Module.End.mem_eigenspace_iff.mp hv
  have he : V.zeroMode h 1 e = c • (e:A) := congrArg Subtype.val eq
  have nil := root_locally_nil V h e c hc he
  have neg : V.zeroMode e 1 h = -(c • (e:A)) := by
    have a : ⁅e,h⁆ = -(c • e) := (lie_skew e h).symm.trans (congrArg Neg.neg eq)
    exact congrArg Subtype.val a
  have nz : (e:A) ≠ 0 := fun he => ne (Subtype.ext he)
  have self : V.zeroMode e 1 e = 0 := congrArg Subtype.val (lie_self e)
  have inf := inner_line V e nil h (by rw [neg]; exact neg_ne_zero.mpr (smul_ne_zero hc nz))
    (by rw [neg,map_neg,map_smul,self,smul_zero,neg_zero])
  exact inf.false

theorem finite_semisimple_quiet (fin : Finite (Aut V))
    (ss : LieAlgebra.IsSemisimple ℂ (V.grading 1)) : V.grading 1 = ⊥ := by
  by_contra nz
  have nt := Submodule.nontrivial_iff_ne_bot.mpr nz
  have nil := finite_implies_nilpotent V fin
  have hb : LieAlgebra.radical ℂ (V.grading 1) = ⊥ := LieAlgebra.radical_eq_bot
  have ht : LieAlgebra.radical ℂ (V.grading 1) = ⊤ := LieAlgebra.radical_eq_top_of_isSolvable ℂ _
  exact top_ne_bot (ht.symm.trans hb)

#print axioms finite_semisimple_quiet
#print axioms finite_implies_nilpotent
end MonsterRoute
