import PlusModules
import MixedRoute

/-! One static calculation in the concrete Leech-plus algebra suffices
for every quiet extension in which it is the full fixed space of an
involution. This calculation has a finite test by C₂ cofiniteness. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Module
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {Y : Obj} {z : Aut Y.V}

theorem plus_starts (hy : Good Y) (quiet : Y.quiet)
    (I : FixedCopy leechVOAPlus z) (per : z^2 = 1) : FixedCopy.Starts z 2 := by
  have charge := (I.j.charge hy.1).trans (((forgetFixed leechTheta).charge leech_good.1).symm.trans
    leechVOA_centralCharge)
  have dim := all_weight_two Y.V hy.2.1 hy.2.2 charge
  constructor
  · by_contra! no
    have held (x) (hx : x ∈ Y.V.grading 2) : z x = x := by
      have m : z x - x ∈ part z (-1) := mem.mpr (by
        rw [map_sub,← Aut.mul_apply,← pow_two,per,Aut.one_apply,neg_one_smul,neg_sub])
      exact sub_eq_zero.mp (no _ m ((Y.V.grading 2).sub_mem (z.map_grading hx) hx))
    let F : leechVOAPlus.grading 2 →ₗ[ℂ] Y.V.grading 2 :=
      (I.j.f.comp (leechVOAPlus.grading 2).subtype).codRestrict _ (fun x => I.j.grade _ x.property)
    have onto : Function.Surjective F := by
      intro x
      obtain ⟨u,hu⟩ := (I.range _).mp (held _ x.property)
      have h : u ∈ leechVOAPlus.grading 2 := by
        rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
        apply I.j.inj
        rw [I.j.hom.map_L I.j.conformal,map_smul,hu,Y.V.L_zero_grading _ x.property]
      exact ⟨⟨u,h⟩,Subtype.ext hu⟩
    let := leechVOAPlus.finrank 2
    have t := LinearMap.finrank_le_finrank_of_surjective onto
    rw [leechVOAPlus_finrank_grading_two,dim] at t
    omega
  · intro i lt x hx m
    rcases lt_trichotomy i 0 with neg|rfl|pos
    · rwa [Y.V.positivity i neg,Submodule.mem_bot] at m
    · obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (Y.V.vacuum_grade.le m)
      have t := mem.mp hx
      rw [map_smul,z.map_vacuum,neg_one_smul] at t
      exact neg_fixed_zero _ t.symm
    · rw [show i = 1 by omega,show Y.V.grading 1 = ⊥ from quiet,Submodule.mem_bot] at m
      exact m

def PlusTest : Prop := relations leechVOAPlus 2 = ⊤

theorem plus_identifies (test : PlusTest) (hy : Good Y) (quiet : Y.quiet)
    (I : FixedCopy leechVOAPlus z) (per : z^2 = 1) : point Y = moonPoint := by
  obtain ⟨w,_,_,ow,fix,_⟩ := inversion_cyclic.2.2
  let J : FixedCopy leechVOAPlus w := ⟨inversionEmbedding,fix⟩
  have pw : w^2 = 1 := by rw [← ow,pow_orderOf_eq_one]
  exact same.mpr (I.compare_lowest J (by norm_num; exact test) hy.2.1 moon_good.2.1 per pw
    (plus_starts hy quiet I per) (plus_starts moon_good VnatVOA_grading_one J pw))

section
open ModuleVacuum
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {d : ℂ}

/- The leading-term induction follows FiniteZhu.lower_terms. Here all
lower grades can also use commutators and the specified central action. -/
private theorem lower_plus {p : ℕ} {q : ℤ} {a b : A} (ha : a ∈ V.grading p)
    (hb : b ∈ V.grading q) (nn : 0 ≤ q)
    (smaller : ∀ k : ℤ, 0 < k → k < p+q+1 → V.grading k ≤ relations V d) :
    V.smul a (-2) b ∈ relations V d := by
  have h : (∑ i ∈ Finset.range (p+1), cbz (p:ℤ) (i:ℤ) • V.smul a ((i:ℤ)-2) b) ∈ relations V d :=
    relations_zhu (residue_base_mem_O V ha b)
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.cast_zero,cbz_zero,one_smul,zero_sub] at h
  have t : (∑ j ∈ Finset.range p, cbz (p:ℤ) ((j+1:ℕ):ℤ) •
      V.smul a (((j+1:ℕ):ℤ)-2) b) ∈ relations V d := by
    refine (relations V d).sum_mem fun j hj => (relations V d).smul_mem _ ?_
    have := Finset.mem_range.mp hj
    exact smaller _ (by omega) (by omega) (V.smul_mem_grading ha hb (((j+1:ℕ):ℤ)-2))
  simpa only [add_sub_cancel_left] using (relations V d).sub_mem h t

theorem relations_cutoff (N : ℕ) (cut : ∀ n : ℤ, N ≤ n → V.grading n ≤ O₂ V)
    (test : ∀ n : ℤ, 0 < n → n < N → V.grading n ≤ relations V d) : ∀ n : ℤ, 0 < n → V.grading n ≤ relations V d := by
  suffices ∀ b : ℕ, ∀ n : ℤ, 0 < n → n < b → V.grading n ≤ relations V d from
    fun n pos => this (n.toNat+1) n pos (by omega)
  intro b
  induction b with
  | zero => intro n pos lt; omega
  | succ b ih =>
    intro n pos lt x hx
    rcases lt_or_ge n N with low|high
    · exact test n pos low hx
    have g := O₂_inf_grading_le_span_deg V n
      (show x ∈ O₂ V ⊓ V.grading n from ⟨cut n high hx,hx⟩)
    refine Submodule.span_le.mpr ?_ g
    rintro _ ⟨p,q,a,v,ha,hv,deg,rfl⟩
    rcases lt_or_ge p 0 with neg|np
    · rw [V.positivity _ neg,Submodule.mem_bot] at ha
      rw [ha,PreVertexAlgebra.smul_zero_left]
      exact (relations V d).zero_mem
    rcases lt_or_ge q 0 with neg|nq
    · rw [V.positivity _ neg,Submodule.mem_bot] at hv
      rw [hv,PreVertexAlgebra.smul_zero_right]
      exact (relations V d).zero_mem
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, p = (m:ℤ) := ⟨p.toNat,by omega⟩
    exact lower_plus ha hv nq (fun k hk l => ih k hk (by omega))

theorem relations_finite (cof : C2Cofinite V) (d : ℂ) :
    ∃ N : ℕ, (∀ n : ℤ, N ≤ n → V.grading n ≤ O₂ V) ∧
      (relations V d = ⊤ ↔ ∀ n : ℤ, 0 < n → n < N → V.grading n ≤ relations V d) := by
  obtain ⟨N,h⟩ := exists_grading_le_O₂ V cof
  refine ⟨N,h,fun full _ _ _ => by rw [full]; exact le_top,fun test => ?_⟩
  apply eq_top_iff.mpr
  intro x _
  apply DoubleCover.by_grade V (fun y => y ∈ relations V d) _
    (fun _ _ p q => (relations V d).add_mem p q) x
  intro i y hy
  rcases lt_trichotomy i 0 with neg|rfl|pos
  · rw [V.positivity i neg,Submodule.mem_bot] at hy
    rw [hy]
    exact Submodule.zero_mem _
  · obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le hy)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl (.inl (.inl rfl))))
  exact relations_cutoff N h test i pos hy
end

theorem plus_finite :
    ∃ N : ℕ, (∀ n : ℤ, N ≤ n → leechVOAPlus.grading n ≤ O₂ leechVOAPlus) ∧
      (PlusTest ↔ ∀ n : ℤ, 0 < n → n < N → leechVOAPlus.grading n ≤ relations leechVOAPlus 2) :=
  relations_finite plus_cofinite 2

#print axioms plus_identifies
#print axioms plus_finite
end MonsterRoute.Canonical
