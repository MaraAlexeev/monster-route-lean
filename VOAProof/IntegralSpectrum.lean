/-
Portions adapted from LeanVOA, Classification/COne/LatticeRational{,2}.lean.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in LeanVOA-LICENSE.txt.
-/
import ModuleVacuum
import VOA.Classification.COne.LatticeReconstruction

/-! Integral spectrum in every lattice direction on an arbitrary admissible
module. Using the current of the charge itself makes the translation
coefficient one, even when the Heisenberg level is far from one. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module VOA.Classification.COne
open VOA.Classification.COne.LatRec HeisSvN HeisSvN.HeisRep
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {L : VOA.IntegralLattice.{0}}

structure LatticeData (V : VertexOperatorAlgebra A) (L : VOA.IntegralLattice.{0}) where
  pos : L.PosDef
  perfect : ∀ f : L.carrier →ₗ[ℤ] ℤ, ∃ y, ∀ x, L.form x y = f x
  h : L.carrier →+ A
  grade : ∀ a, h a ∈ V.grading 1
  hh : ∀ a b i, 0 ≤ i → V.smul (h a) i (h b) =
    if i = 1 then (L.form a b : ℂ) • V.vacuum else 0
  e : L.carrier → A
  high : ∀ a b, IsVacE V (h a) (L.form a b : ℂ) (e b)
  tr : ∀ a, V.smul (e a) (-2) V.vacuum = V.smul (h a) (-1) (e a)
  opposite : ∀ a, ∃ l : ℤ, ∃ z : ℂ, z ≠ 0 ∧ V.smul (e a) l (e (-a)) = z • V.vacuum ∧
    ∀ i : ℤ, 0 < i → V.smul (e a) (l+i) (e (-a)) = 0
  omega_mem : V.conformalVector ∈ Submodule.span ℂ {v | ∃ a b, v = V.smul (h a) (-1) (h b)}

namespace LatticeData
variable (d : LatticeData V L) (N : AdmissibleModule V M) {a : L.carrier} (na : a ≠ 0)

theorem comm (T : WeakModule V M) (a b : L.carrier) (p q : ℤ) (x : M) :
    T.act (d.h a) p (T.act (d.h b) q x) - T.act (d.h b) q (T.act (d.h a) p x) =
      (if p + q = 0 then (p : ℂ) * L.form a b else 0) • x := by
  have hJ := T.jacobi (d.h a) (d.h b) x 0 p q
  rw [finsum_eq_single _ (0 : ℤ) (fun i hi => by rw [cbz_zero_left, ite_eq_right hi, mul_zero, zero_smul]),
    finsum_eq_single _ (1 : ℤ) (fun i hi => by
      rcases lt_or_ge i 0 with hneg | hnn
      · rw [cbz_apply_neg _ hneg, zero_smul]
      · rw [zero_add, d.hh a b _ hnn, ite_eq_right hi, map_zero]
        simp)] at hJ
  simp only [zero_add, add_zero, sub_zero, cbz_zero, negOnePow, mul_one] at hJ
  rw [ite_eq_left (Even.zero : Even (0 : ℤ)), one_smul, one_smul] at hJ
  rw [d.hh a b _ (by norm_num : (0 : ℤ) ≤ 1), ite_eq_left rfl, map_smul, mode_smul, LinearMap.smul_apply, T.vacuum_YM, mode_one,
    cbz_apply_nonneg _ (by norm_num)] at hJ
  rw [WeakModule.act_def, WeakModule.act_def, WeakModule.act_def, WeakModule.act_def, hJ]
  simp only [gBinom, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero,
    Nat.factorial_one, Nat.cast_one, div_one, Int.toNat_one]
  by_cases hpq : p + q = 0
  · rw [ite_eq_left (by omega), ite_eq_left hpq]; simp [smul_smul]
  · rw [ite_eq_right (by omega), ite_eq_right hpq]; simp

def rep (na : a ≠ 0) : HeisRep M where
  a n := mode (N.YM (d.h a)) n
  κ := L.form a a
  κ_ne := Int.cast_ne_zero.mpr (d.pos a na).ne'
  comm p q := by
    refine LinearMap.ext fun x => ?_
    have h := d.comm N.toWeakModule a a p q x
    simp only [WeakModule.act_def] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, h]
  bdd x := by
    have hx : x ∈ ⨆ k, N.lev k := by rw [N.lev_iSup_eq_top]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem k y hy =>
      refine ⟨k.toNat, fun n hn => ?_⟩
      have h := N.act_lev (d.grade a) hy (p := n)
      rw [N.lev_eq_bot_of_neg _ (by omega), Submodule.mem_bot] at h
      exact h
    | zero => exact ⟨0, fun n _ => map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨Ny, hNy⟩ := hy
      obtain ⟨Nz, hNz⟩ := hz
      refine ⟨max Ny Nz, fun n hn => ?_⟩
      rw [map_add, hNy n (by omega), hNz n (by omega), add_zero]
  nilp x n hn := by
    have hx : x ∈ ⨆ k, N.lev k := by rw [N.lev_iSup_eq_top]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem k y hy =>
      have hlev : ∀ J : ℕ, (mode (N.YM (d.h a)) n ^ J) y ∈ N.lev (k - n * J) := by
        intro J
        induction J with
        | zero => simpa using hy
        | succ J ih =>
          rw [pow_succ', Module.End.mul_apply]
          have h := N.act_lev (d.grade a) ih (p := n)
          convert h using 2
          push_cast; ring
      refine ⟨k.toNat + 1, ?_⟩
      have h := hlev (k.toNat + 1)
      have hle : ((k.toNat + 1 : ℕ) : ℤ) ≤ n * ((k.toNat + 1 : ℕ) : ℤ) :=
        le_mul_of_one_le_left (by positivity) (by omega)
      rw [N.lev_eq_bot_of_neg _ (by push_cast at hle ⊢; omega), Submodule.mem_bot] at h
      exact h
    | zero => exact ⟨0, map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨Jy, hJy⟩ := hy
      obtain ⟨Jz, hJz⟩ := hz
      refine ⟨Jy + Jz, ?_⟩
      have e1 : (mode (N.YM (d.h a)) n ^ (Jy + Jz)) y = 0 := by
        rw [add_comm, pow_add, Module.End.mul_apply, hJy, map_zero]
      have e2 : (mode (N.YM (d.h a)) n ^ (Jy + Jz)) z = 0 := by
        rw [pow_add, Module.End.mul_apply, hJz, map_zero]
      rw [map_add, e1, e2, add_zero]

private theorem projected (H : HeisRep M) (e : ℤ → End ℂ M) (c : ℂ) (S : Set ℂ)
    (hS : ∀ k : ℤ, c - ((k : ℂ) + 1) ∈ S)
    (hcomm : ∀ (p q : ℤ) (x : M), H.a p (e q x) - e q (H.a p x) = c • e (p + q) x)
    (hder : ∀ (k : ℤ) (ω : M), ω ∈ H.vac →
      (H.proj (e k (H.a 0 ω)) : M) = (-((k : ℂ) + 1)) • (H.proj (e k ω) : M))
    (y : M) (k : ℤ) : (H.proj (e k y) : M) ∈ H.eigSpan S := by
  let T : Submodule ℂ M :=
    { carrier := {y | ∀ k : ℤ, (H.proj (e k y) : M) ∈ H.eigSpan S}
      add_mem' := by
        intro x y hx hy k
        simp only [Set.mem_ofPred_eq, map_add, Submodule.coe_add] at hx hy ⊢
        exact Submodule.add_mem _ (hx k) (hy k)
      zero_mem' := by intro k; simp
      smul_mem' := by
        intro r x hx k
        simp only [Set.mem_ofPred_eq, map_smul, Submodule.coe_smul] at hx ⊢
        exact Submodule.smul_mem _ r (hx k) }
  have hT : T = ⊤ := by
    refine H.eq_top_of_vac_le T ?_ ?_
    · intro ω hω k
      refine Submodule.subset_span ⟨(H.proj (e k ω)).2, c - ((k : ℂ) + 1), hS k, ?_⟩
      have h1 := hcomm 0 k ω
      rw [zero_add, sub_eq_iff_eq_add] at h1
      rw [← proj_a_zero, h1, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
        hder k ω hω, ← add_smul]
      congr 1
    · intro n hn y hy k
      have h1 := hcomm n k y
      rw [sub_eq_iff_eq_add] at h1
      have h2 : e k (H.a n y) = H.a n (e k y) - c • e (n + k) y := by
        rw [h1]; abel
      rw [h2, map_sub, H.proj_a_neg hn, zero_sub, map_smul, Submodule.coe_neg,
        Submodule.coe_smul]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ c (hy (n + k)))
  have hy : y ∈ T := by rw [hT]; trivial
  exact hy k

private theorem derivative (na : a ≠ 0) (k : ℤ) (x : M) (hx : x ∈ (d.rep N na).vac) :
    ((d.rep N na).proj (mode (N.YM (d.e a)) k ((d.rep N na).a 0 x)) : M) =
      (-((k : ℂ) + 1)) • ((d.rep N na).proj (mode (N.YM (d.e a)) k x) : M) := by
  have ha : ∀ n y, (d.rep N na).a n y = mode (N.YM (d.h a)) n y := fun _ _ => rfl
  set H := d.rep N na
  set e := d.e a
  -- translation covariance
  have hT := act_T_covariance N.toWeakModule e (k + 1) x
  have hL : V.L (-1) e = V.smul e (-2) V.vacuum := by
    have hc := creation_pow V e 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hc
    rw [T_eq_Lneg1, show (-(1 : ℤ) - 1) = -2 from by norm_num] at hc
    exact hc.symm
  rw [hL, show V.smul e (-2) V.vacuum = V.smul (d.h a) (-1) e from d.tr a,
    WeakModule.act_def, WeakModule.act_def, add_sub_cancel_right] at hT
  -- the iterate formula
  have hI := module_iterate0 N.toWeakModule (d.h a) e x (-1) (k + 1)
  obtain ⟨Ne, hNe⟩ := N.truncation e x
  set f : ℤ → M := fun i => (negOnePow i * cbz (-1) i) •
    (mode (N.YM (d.h a)) (-1 - i) (mode (N.YM e) (k + 1 + i) x)
      - negOnePow (-1) • mode (N.YM e) (-1 + (k + 1) - i) (mode (N.YM (d.h a)) i x)) with hf
  have hsupp : Function.support f ⊆ (Finset.Icc 0 (max (Ne - (k + 1)) 1) : Set ℤ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hni
    apply hi
    rcases lt_or_ge i 0 with hneg | hnn
    · rw [hf]; simp only; rw [cbz_apply_neg _ hneg, mul_zero, zero_smul]
    · have hgt : max (Ne - (k + 1)) 1 < i := by
        by_contra h; exact hni ⟨hnn, by omega⟩
      rw [hf]; simp only
      rw [hNe (k + 1 + i) (by omega), ← ha i x, (H.mem_vac.mp hx) i (by omega), map_zero, map_zero,
        smul_zero, sub_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset f hsupp] at hI
  have hproj := congrArg (fun y => (H.proj y : M)) hI
  simp only [map_sum, Submodule.coe_sum] at hproj
  rw [Finset.sum_eq_single 0] at hproj
  · -- the `i = 0` term
    have h0 : (H.proj (f 0) : M) = (H.proj (mode (N.YM e) k (H.a 0 x)) : M) := by
      rw [hf]
      simp only
      rw [map_smul, map_sub, map_smul, ← ha (-1 - 0) _, ← ha 0 x, H.proj_a_neg (by norm_num)]
      simp [negOnePow, cbz_apply_nonneg, gBinom]
    rw [h0] at hproj
    rw [← hproj]
    have hT' := congrArg (fun y => (H.proj y : M)) hT
    simp only [map_smul, Submodule.coe_smul] at hT'
    simpa using hT'
  · intro i hi hi0
    have hipos : 0 < i := by
      rw [Finset.mem_Icc] at hi; omega
    rw [hf]
    simp only
    rw [map_smul, map_sub, map_smul, ← ha (-1 - i) _, ← ha i x, H.proj_a_neg (by omega),
      (H.mem_vac.mp hx) i hipos, map_zero, map_zero, smul_zero, sub_zero, smul_zero,
      Submodule.coe_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h

private theorem spectrum_vac (na : a ≠ 0) :
    (d.rep N na).vac ≤ (d.rep N na).eigSpan (Set.range (Int.cast : ℤ → ℂ)) := by
  intro x hx
  set H := d.rep N na
  obtain ⟨ℓ,ε,hε,top,van⟩ := d.opposite a
  set u := d.e a
  set v := d.e (-a)
  set S := Set.range (Int.cast : ℤ → ℂ)
  obtain ⟨Nu, hNu⟩ := N.truncation u x
  set p : ℤ := max Nu 0
  have hJ := N.jacobi u v x ℓ p (-1 - p)
  -- right-hand side: `ε x`
  have hR : (∑ᶠ i : ℤ, cbz p i • mode (N.YM (V.smul u (ℓ + i) v)) (p + (-1 - p) - i) x) = ε • x := by
    rw [finsum_eq_single _ (0 : ℤ)]
    · rw [cbz_apply_nonneg _ le_rfl, add_zero, sub_zero,
        show p + (-1 - p) = -1 by ring, top, map_smul, N.vacuum_YM, mode_smul, mode_one]
      simp [gBinom]
    · intro i hi
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · rw [cbz_apply_neg _ hneg, zero_smul]
      · rw [van i hpos]
        simp
  rw [hR] at hJ
  -- every left-hand term lies in `π⁻¹(eigSpan)`
  set E := H.eigSpan S
  set T : Submodule ℂ M := E.comap (H.vac.subtype.comp H.proj)
  have hspec : ∀ (k : ℤ) (y : M), (H.proj (mode (N.YM u) k y) : M) ∈ E := by
    intro k y
    refine projected H (fun q => mode (N.YM u) q) (L.form a a) S ?_
      (chg_comm N.toWeakModule (d.high a a)) (d.derivative N na) y k
    intro j
    exact ⟨L.form a a - (j+1), by push_cast; rfl⟩
  have hmem : ε • x ∈ T := by
    rw [← hJ]
    refine finsum_mem_submodule' T _ fun i => ?_
    rcases lt_or_ge i 0 with hneg | hnn
    · rw [cbz_apply_neg _ hneg, mul_zero, zero_smul]; exact T.zero_mem
    · rw [hNu (p + i) (by omega), map_zero, smul_zero, sub_zero]
      refine T.smul_mem _ ?_
      exact hspec _ _
  have hx' : ε • x ∈ E := by
    have h := hmem
    simp only [T, Submodule.mem_comap, LinearMap.comp_apply, Submodule.subtype_apply, map_smul,
      H.proj_of_mem_vac hx] at h
    exact h
  have := E.smul_mem ε⁻¹ hx'
  rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at this

theorem spectrum (na : a ≠ 0) :
    (⨆ j : ℤ, Module.End.eigenspace ((d.rep N na).a 0)
      ((j : ℂ))) = ⊤ := by
  set H := d.rep N na with hH
  set E := ⨆ j : ℤ, Module.End.eigenspace (H.a 0) ((j : ℂ))
  refine H.eq_top_of_vac_le E ?_ ?_
  · refine le_trans (d.spectrum_vac N na) ?_
    rw [HeisSvN.HeisRep.eigSpan, Submodule.span_le]
    rintro v ⟨-, μ, ⟨j, rfl⟩, hv⟩
    exact Submodule.mem_iSup_of_mem j (Module.End.mem_eigenspace_iff.mpr hv)
  · intro n _ x hx
    induction hx using Submodule.iSup_induction' with
    | mem j y hy =>
      refine Submodule.mem_iSup_of_mem j (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [Module.End.mem_eigenspace_iff] at hy
      rw [H.a_zero_comm, hy, map_smul]
    | zero => rw [map_zero]; exact E.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact E.add_mem hy hz

#print axioms spectrum
end LatticeData
end MonsterRoute.Canonical
