import TwistedLowering

namespace MonsterRoute.Twist
open VOA VOA.Moonshine VOA.TwistedHeisenberg
open VOA.Moonshine.LatticeTwisted VOA.IntegralLattice VOA.LatGen
open VOA.Moonshine.Extraspecial VOA.Moonshine.FrameT
open scoped TensorProduct

def Stable (U : Submodule ℂ Tw) :=
  ∀ u k x, x ∈ U → leechTwistedModule.YM u k x ∈ U

theorem osc_stable {U} (h : Stable U) (b : Fin 24) (k : ℤ) (x) (hx : x ∈ U) :
    (modeT 24 b k).rTensor leechT x ∈ U := by
  obtain ⟨u,_,eq⟩ := leechTwistedModule_hgen b
  rw [← eq]
  exact h u k x hx

theorem all_ground {U} (h : Stable U) {t : leechT} (ne : t ≠ 0)
    (ht : vacT 24 ⊗ₜ t ∈ U) (s : leechT) : vacT 24 ⊗ₜ s ∈ U := by
  obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective (alg (cocMat leech)) ne s
  rw [LinearMap.toSpanSingleton_apply] at ha
  let f : alg (cocMat leech) →ₗ[ℂ] leechT :=
    { toFun := fun b => b • t
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun _ _ => smul_assoc _ _ _ }
  have hs : s ∈ Submodule.span ℂ (Set.range (f ∘ eA leech)) := by
    have mem : a ∈ Submodule.span ℂ (Set.range (eA leech)) := by rw [span_eA]; trivial
    have t1 := Submodule.mem_map_of_mem (f := f) mem
    rw [Submodule.map_span,← Set.range_comp] at t1
    rw [← ha]
    exact t1
  clear ha
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    have m := h (echg leech b) (leech.form b b - 2) _ ht
    rw [leechTwistedModule_echg_vac] at m
    have q := U.smul_mem (((2:ℂ) ^ (-(leech.form b b)))⁻¹) m
    rw [smul_smul,inv_mul_cancel₀ (zpow_ne_zero _ two_ne_zero),one_smul] at q
    exact q
  | zero => simp
  | add _ _ _ _ hx hy => rw [TensorProduct.tmul_add]; exact U.add_mem hx hy
  | smul c _ _ hx => rw [TensorProduct.tmul_smul]; exact U.smul_mem c hx

theorem all_fock {U} (h : Stable U) (t : leechT) (ht : vacT 24 ⊗ₜ t ∈ U)
    (y : FockT 24) : y ⊗ₜ t ∈ U := by
  have hw (l : List Var) : creationWordT 24 l (vacT 24) ⊗ₜ t ∈ U := by
    induction l with
    | nil => simpa [creationWordT] using ht
    | cons v l ih =>
      have m := osc_stable h v.2 (-(2 * (v.1:ℤ) + 1)) _ ih
      rw [LinearMap.rTensor_tmul] at m
      exact m
  have hy : y ∈ Submodule.span ℂ (Set.range fun l => creationWordT 24 l (vacT 24)) := by
    rw [span_creationWordT_vacT]; trivial
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨l,rfl⟩ := hz; exact hw l
  | zero => simp
  | add _ _ _ _ hx hy => rw [TensorProduct.add_tmul]; exact U.add_mem hx hy
  | smul c _ _ hx => rw [← TensorProduct.smul_tmul']; exact U.smul_mem c hx

theorem irreducible (U : Submodule ℂ Tw) (h : Stable U) : U = ⊥ ∨ U = ⊤ := by
  by_cases z : U = ⊥
  · exact Or.inl z
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨t,nt,ht⟩ := ground U (fun v => osc_stable h v.2 _) x hx ne
  right
  rw [eq_top_iff]
  intro y hy
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => exact U.zero_mem
  | add _ _ ha hb => exact U.add_mem ha hb
  | tmul p s => exact all_fock h s (all_ground h nt ht s) p

#print axioms irreducible
end MonsterRoute.Twist
