import HalfCyclic

/-! Lowest weights in simple twists need no positivity or grid input.
The modes generate inside one translated lattice. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} (T : TwistedModule g n M)
    (pos : 0 < n) (per : g^n = 1)
    (simple : ∀ S : Submodule ℂ M, (∀ u k x, x ∈ S → T.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤)
include pos per simple

theorem simple_coset (a : ℂ) (live : T.weight a ≠ ⊥) :
    ∀ w, T.weight w ≠ ⊥ → ∃ k : ℤ, w = a + k/n := by
  let S := ⨆ k : ℤ, T.weight (a+k/n)
  have all : S = ⊤ := by
    apply (simple S ?_).resolve_left (fun z => live (eq_bot_iff.mpr (by
      have t := le_iSup (fun k : ℤ => T.weight (a+k/n)) 0
      change _ ≤ S at t
      simpa only [Int.cast_zero,zero_div,add_zero,z] using t)))
    intro u k x hx
    let B : A →ₗ[ℂ] M := {
      toFun := fun v => T.YM v k x
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
    change u ∈ S.comap B
    have top : ⊤ ≤ S.comap B := by
      rw [← V.isInternal.submodule_iSup_eq_top]
      intro v hv
      refine (show (⨆ d, V.grading d) ≤ S.comap B from iSup_le (fun d y hy => ?_)) hv
      have t : S ≤ S.comap (T.YM y k) := by
        refine iSup_le fun l z hz => ?_
        apply (le_iSup (fun m : ℤ => T.weight (a+m/n)) (l+(d-1)*n-k))
        have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
        rw [show a+((l+(d-1)*n-k:ℤ):ℂ)/n = a+l/n+d-k/n-1 by push_cast;field_simp;ring]
        exact shifts T pos per hy hz k
      exact t hx
    exact top trivial
  intro w h
  by_contra! no
  let H := T.YM V.conformalVector n
  have t : S ≤ ⨆ b, ⨆ (_ : b ≠ w), H.eigenspace b := by
    refine iSup_le fun k => le_trans ?_ (le_iSup (fun b => ⨆ _ : b ≠ w, H.eigenspace b) (a+k/n))
    exact le_trans (fun x hx => End.mem_eigenspace_iff.mpr (T.L0_weight _ x hx))
      (le_iSup (fun _ : a+k/n ≠ w => H.eigenspace (a+k/n)) (no k).symm)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact nx ((Submodule.disjoint_def.mp (iSupIndep_def.mp H.eigenspaces_iSupIndep w)) x
    (End.mem_eigenspace_iff.mpr (T.L0_weight _ x hx)) (t (by rw [all];trivial)))

theorem simple_bottom (x : M) (nx : x ≠ 0) :
    ∃ a, Bottom T a ∧ T.weight a ≠ ⊥ := by
  have live : ∃ a, T.weight a ≠ ⊥ := by
    by_contra! empty
    have m : x ∈ ⨆ a, T.weight a := by rw [T.isInternal.submodule_iSup_eq_top]; trivial
    exact nx ((show (⨆ a, T.weight a) ≤ ⊥ from iSup_le (fun a => (empty a).le)) m)
  obtain ⟨a,ha⟩ := live
  obtain ⟨b,h⟩ := T.boundedBelow
  have pn : (0:ℝ) < n := by exact_mod_cast pos
  have re (k : ℤ) : (a+k/n).re = a.re+(k:ℝ)/n := by
    rw [show (k:ℂ)/n = (((k:ℝ)/n):ℝ) by push_cast;rfl,Complex.add_re,Complex.ofReal_re]
  obtain ⟨l,u,v⟩ := Int.exists_least_of_bdd (P := fun i : ℤ => T.weight (a+i/n) ≠ ⊥) (by
    refine ⟨⌊(b-a.re)*n⌋,fun i hi => ?_⟩
    have q := h _ hi
    rw [re] at q
    have z := (Int.floor_le ((b-a.re)*n)).trans ((le_div_iff₀ pn).mp (by linarith : b-a.re ≤ (i:ℝ)/n))
    exact_mod_cast z) ⟨0,by simpa using ha⟩
  refine ⟨_,fun w hw => ?_,u⟩
  obtain ⟨m,rfl⟩ := simple_coset T pos per simple a ha w hw
  rw [re,re]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast v m hw) pn.le)

#print axioms simple_bottom
end MonsterRoute.Fractional
