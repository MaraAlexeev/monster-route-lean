import DescendantSeries

/-! Assemble homogeneous bilinear maps into one family of modes.
An index p denotes the rational mode p/D. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}




def assemble {ι : Type} [DecidableEq ι] (U : ι → Submodule ℂ A) (hu : DirectSum.IsInternal U)
    (f : ι → A →ₗ[ℂ] B) : A →ₗ[ℂ] B :=
  (DirectSum.toModule ℂ ι B (fun i => (f i).comp (U i).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hu).symm.toLinearMap

theorem assemble_eq {ι : Type} [DecidableEq ι] {U : ι → Submodule ℂ A} (hu : DirectSum.IsInternal U)
    (f : ι → A →ₗ[ℂ] B) {i x} (hx : x ∈ U i) : assemble U hu f x = f i x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hu
  let y := DirectSum.lof ℂ ι (fun j => ↥(U j)) i ⟨x,hx⟩
  have eq : e y = x := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ι B (fun j => (f j).comp (U j).subtype) (e.symm x) = _
  rw [← eq,e.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof]
  rfl

abbrev Graded (s : Sample (g^i) n) (B : Type) [AddCommGroup B] [Module ℂ B] :=
  ℤ → ℂ → ℤ → ℕ → B →ₗ[ℂ] s.carrier →ₗ[ℂ] A

def Fits (n D : ℕ) (m : ℤ) (h : ℂ) (p : ℤ) (t : ℤ × ℕ) :=
  (t.1:ℂ)/n = h-m-1 ∧ (p:ℂ) = D*((m:ℂ)+h-t.2-1)

theorem fits_unique {D : ℕ} (pn : 0 < n) (pd : 0 < D) {m h p u v}
    (x : Fits n D m h p u) (y : Fits n D m h p v) : u = v := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have nd : (D:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  apply Prod.ext
  · exact_mod_cast (div_left_inj' nn).mp (x.1.trans y.1.symm)
  · have t := mul_left_cancel₀ nd (x.2.symm.trans y.2)
    have e : (u.2:ℂ) = v.2 := by linear_combination -t
    exact_mod_cast e

open Classical in
def slot (s : Sample (g^i) n) (D : ℕ) (f : Graded s B) (p m : ℤ) (h : ℂ) :=
  if e : ∃ t, Fits n D m h p t then f m h e.choose.1 e.choose.2 else 0

def modes (W : VertexOperatorAlgebra B) (s : Sample (g^i) n) (D : ℕ) (f : Graded s B)
    (p : ℤ) : B →ₗ[ℂ] s.carrier →ₗ[ℂ] A :=
  assemble W.grading W.isInternal fun m =>
    (assemble s.twist.weight s.twist.isInternal fun h => (slot s D f p m h).flip).flip

variable {D : ℕ} {m : ℤ} {h : ℂ} {y : B} {x : s.carrier}

theorem mode_slot (f : Graded s B) (p : ℤ) (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) :
    modes W s D f p y x = slot s D f p m h y x := by
  rw [modes,assemble_eq _ _ my,LinearMap.flip_apply,assemble_eq _ _ wx,LinearMap.flip_apply]

theorem mode_eq (pn : 0 < n) (pd : 0 < D) (f : Graded s B)
    (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) {p k d}
    (fit : Fits n D m h p (k,d)) : modes W s D f p y x = f m h k d y x := by
  have e := Exists.intro (p := Fits n D m h p) (k,d) fit
  rw [mode_slot f p my wx,slot,dite_eq_left e,fits_unique pn pd e.choose_spec fit]

theorem mode_zero (f : Graded s B)
    (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) {p}
    (miss : ∀ t, ¬ Fits n D m h p t) : modes W s D f p y x = 0 := by
  rw [mode_slot f p my wx,slot,dite_eq_right (not_exists.mpr miss)]
  rfl

/-- Truncation holds on the entire direct sums. No phase assumption is needed. -/
theorem mode_cut (W : VertexOperatorAlgebra B) (s : Sample (g^i) n)
    (D : ℕ) (f : Graded s B) (y : B) (x : s.carrier) :
    ∃ K : ℤ, ∀ p ≥ K, modes W s D f p y x = 0 := by
  have u : y ∈ ⨆ m, W.grading m := by rw [W.isInternal.submodule_iSup_eq_top]; trivial
  have v : x ∈ ⨆ h, s.twist.weight h := by rw [s.twist.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction W.grading
    (motive := fun y => ∃ K : ℤ, ∀ p ≥ K, modes W s D f p y x = 0) u ?_ ⟨0,by simp⟩ ?_
  · intro m y my
    refine Submodule.iSup_induction s.twist.weight
      (motive := fun x => ∃ K : ℤ, ∀ p ≥ K, modes W s D f p y x = 0) v ?_ ⟨0,by simp⟩ ?_
    · intro h x wx
      obtain ⟨K,hK⟩ := exists_int_gt ((D:ℝ)*((m:ℝ)+h.re-1))
      refine ⟨K,fun p hp => mode_zero f my wx (fun t ht => ?_)⟩
      have e := congrArg Complex.re ht.2
      simp [Complex.mul_re] at e
      have a : (K:ℝ) ≤ p := by exact_mod_cast hp
      have b : 0 ≤ (D:ℝ)*t.2 := by positivity
      linarith
    · rintro _ _ ⟨a,u⟩ ⟨b,v⟩
      exact ⟨max a b,fun p hp => by rw [map_add,u p (by omega),v p (by omega),add_zero]⟩
  · rintro _ _ ⟨a,u⟩ ⟨b,v⟩
    exact ⟨max a b,fun p hp => by rw [map_add,LinearMap.add_apply,u p (by omega),v p (by omega),add_zero]⟩

#print axioms mode_eq
#print axioms mode_cut
end MonsterRoute.PowerSectors.Desc
end
