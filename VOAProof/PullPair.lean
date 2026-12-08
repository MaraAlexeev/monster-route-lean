import InverseRows

/-! Pulling a functional back along a module map stays in the restricted
dual. In particular a projection onto the shared column dualizes to an
inclusion of the paired column in the inverse row. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Finset
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A}
    (T : OrdVModule V M) (R : OrdVModule V N)
    (H : T.toWeakModule.Hom R.toWeakModule)

theorem ordinary_energy (w : ℂ) (x : M) :
    x ∈ T.weight w ↔ mode (T.YM V.conformalVector) 1 x = w • x := by
  refine ⟨T.L0_weight _ _,fun hx => ?_⟩
  let H := mode (T.YM V.conformalVector) 1
  let R := ⨆ t, ⨆ (_ : t ≠ w), H.eigenspace t
  have inc (t) : T.weight t ≤ H.eigenspace t :=
    fun y hy => End.mem_eigenspace_iff.mpr (T.L0_weight t y hy)
  have all : ⊤ ≤ T.weight w ⊔ R := by
    rw [← T.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun t => ?_
    by_cases h : t = w
    · rw [h]; exact le_sup_left
    · exact (inc t).trans ((le_trans (le_iSup (fun _ : t ≠ w => H.eigenspace t) h)
        (le_iSup (fun s => ⨆ _ : s ≠ w, H.eigenspace s) t)).trans le_sup_right)
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (all (show x ∈ ⊤ from trivial))
  have m : b ∈ H.eigenspace w := by
    have t : x ∈ H.eigenspace w := End.mem_eigenspace_iff.mpr hx
    simpa [← eq] using (H.eigenspace w).sub_mem t (inc w ha)
  have zero := (Submodule.disjoint_def.mp (iSupIndep_def.mp H.eigenspaces_iSupIndep w)) b m hb
  rw [zero,add_zero] at eq
  exact eq ▸ ha

theorem hom_grade {w x} (hx : x ∈ T.weight w) : H.toLinearMap x ∈ R.weight w := by
  rw [ordinary_energy]
  change R.toWeakModule.act V.conformalVector 1 (H.toLinearMap x) = _
  rw [← H.map_act,show T.toWeakModule.act V.conformalVector 1 x = w • x from
    T.L0_weight w x hx,map_smul]

def pullAt (w : ℂ) : Dual ℂ (R.weight w) →ₗ[ℂ] RestrictedDual T where
  toFun f := injAt T w ((pair R (injAt R w f)).comp (H.toLinearMap.comp (T.weight w).subtype))
  map_add' := by intro f h; simp [LinearMap.add_comp]
  map_smul' := by intro c f; simp [LinearMap.smul_comp]

def pull : RestrictedDual R →ₗ[ℂ] RestrictedDual T :=
  DirectSum.toModule ℂ ℂ _ (pullAt T R H)

theorem pull_pair (f : RestrictedDual R) (x : M) :
    pair T (pull T R H f) x = pair R f (H.toLinearMap x) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f h a b => simp only [map_add,LinearMap.add_apply,a,b]
  | of w f =>
    change pair T (pull T R H (injAt R w f)) x = pair R (injAt R w f) (H.toLinearMap x)
    rw [show pull T R H (injAt R w f) = pullAt T R H w f from
      DirectSum.toModule_lof ℂ (φ := pullAt T R H) w f]
    have all : x ∈ ⨆ z, T.weight z := by rw [T.isInternal.submodule_iSup_eq_top];trivial
    refine Submodule.iSup_induction T.weight
      (motive := fun x => pair T (pullAt T R H w f) x = pair R (injAt R w f) (H.toLinearMap x))
      all ?_ (by simp) (by intro x y a b;rw [map_add,map_add,map_add,a,b])
    intro z y hy
    by_cases eq : w = z
    · subst z
      exact dualPairing_lof_self T hy _
    exact (off T _ hy eq).trans (off R f (hom_grade T R H hy) eq).symm

theorem pull_act (u : A) (k : ℤ) (f : RestrictedDual R) :
    pull T R H (mode (YMdual R u) k f) = mode (YMdual T u) k (pull T R H f) := by
  refine DoubleCover.by_grade V
    (fun v => pull T R H (mode (YMdual R v) k f) = mode (YMdual T v) k (pull T R H f)) ?_ ?_ u
  · intro p v hv
    apply restrictedDual_ext_of_pairing
    intro w x hx
    have back (a : RestrictedDual R) (b : M) :
        dualPairing T b (pull T R H a) = dualPairing R (H.toLinearMap b) a := pull_pair T R H a b
    have hy := hom_grade T R H hx
    rw [back,dualPairing_mode_dualAdj R hv k f hy,dualPairing_mode_dualAdj T hv k _ hx,
      back,dualAdj_clean T hv k hx,dualAdj_clean R hv k hy,map_smul H.toLinearMap,map_sum]
    have m (a : A) (l : ℤ) : H.toLinearMap (mode (T.YM a) l x) =
        mode (R.YM a) l (H.toLinearMap x) := H.map_act a l x
    simp only [map_smul,m]
  intro a b h e
  rw [map_add,map_add]
  change pull T R H (mode (YMdual R a) k f + mode (YMdual R b) k f) =
    mode (YMdual T a) k (pull T R H f) + mode (YMdual T b) k (pull T R H f)
  rw [map_add,h,e]

#print axioms pull_pair
#print axioms pull_act
end MonsterRoute.Opposite
end
