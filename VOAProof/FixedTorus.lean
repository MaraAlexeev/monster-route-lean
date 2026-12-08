import HomogeneousJordan

/-! When the fixed algebra is abelian, homogeneous elements of its
centralizer are semisimple. The opposite cyclic degree is decisive. -/
noncomputable section
namespace MonsterRoute.Periodic
open Module LieAlgebra
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (g : L ≃ₗ⁅ℂ⁆ L) {n : ℕ}
set_option maxHeartbeats 800000

def fixedCentralizer : LieSubalgebra ℂ L where
  carrier := {x | ∀ h : L, g h = h → ⁅x,h⁆ = 0}
  zero_mem' := fun _ _ => zero_lie _
  add_mem' := fun hx hy h e => by rw [add_lie,hx h e,hy h e,add_zero]
  smul_mem' := fun c _ hx h e => by rw [smul_lie,hx h e,smul_zero]
  lie_mem' := fun hx hy h e => by rw [lie_lie,hx h e,hy h e,lie_zero,lie_zero,sub_self]

theorem finite_period_ss {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (F : End ℂ E) (hn : 0 < n) (per : F^n = 1) :
    F.IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1:ℂ)
      (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne') one_ne_zero).squarefree (by simp [per])

variable (hn : 0 < n) (per : g.toLieHom.toLinearMap^n = 1)
  (abelian : ∀ x y : L, g x = x → g y = y → ⁅x,y⁆ = 0)

include hn per in
theorem test_opposite {a : ℂ} {x : L} (hx : g x = a • x)
    (test : ∀ (b : ℂ) (y : L), g y = b • y → a*b = 1 → killingForm ℂ L x y = 0) :
    x = 0 := by
  let F : End ℂ L := g.toLieHom.toLinearMap
  apply (IsKilling.killingForm_nondegenerate ℂ L).1
  intro y
  have mem : y ∈ ⨆ b, F.eigenspace b := by
    rw [(finite_period_ss F hn per).iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => killingForm ℂ L x v = 0)
    mem ?_ (map_zero _) (fun u v hu hv => by rw [map_add,hu,hv,zero_add])
  intro b v hv
  have gv : g v = b • v := Module.End.mem_eigenspace_iff.mp hv
  by_cases inv : a*b = 1
  · exact test b v gv inv
  have eq := killingForm_of_equiv_apply g x v
  rw [hx,gv,map_smul (killingForm ℂ L),LinearMap.smul_apply,map_smul,smul_smul,smul_eq_mul] at eq
  exact (mul_eq_zero.mp (show (a*b-1) * killingForm ℂ L x v = 0 by
    rw [sub_mul,eq,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr inv)

include hn per in
private theorem opposite_comm {a b : ℂ} {x y : L} (hx : g x = a • x)
    (cx : x ∈ fixedCentralizer g) (hy : g y = b • y) (inv : a*b = 1) : ⁅x,y⁆ = 0 := by
  apply test_opposite g hn per (a := 1)
  · rw [g.map_lie,hx,hy,smul_lie,lie_smul,smul_smul,inv]
  intro c z gz hz
  rw [one_mul] at hz
  rw [hz,one_smul] at gz
  have zero := (show ∀ h : L, g h = h → ⁅x,h⁆ = 0 from cx) z gz
  change LieModule.traceForm ℂ L L ⁅x,y⁆ z = 0
  rw [LieModule.traceForm_apply_lie_apply',zero,map_zero,neg_zero]

include hn per in
theorem centralizer_semisimple {a : ℂ} (nz : a ≠ 0) {x : L} (hx : g x = a • x)
    (cx : x ∈ fixedCentralizer g) : (ad ℂ L x).IsSemisimple := by
  obtain ⟨z,gz,nil,ss,central⟩ := homogeneous_jordan g nz hx
  have zero : z = 0 := by
    apply test_opposite g hn per gz
    intro b y hy inv
    have e := central y (opposite_comm g hn per hx cx hy inv)
    have comm : Commute (ad ℂ L z) (ad ℂ L y) := by
      change _ * _ = _ * _
      apply LinearMap.ext
      intro w
      change ⁅z,⁅y,w⁆⁆ = ⁅y,⁅z,w⁆⁆
      rw [leibniz_lie,e,zero_lie,zero_add]
    exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
      (comm.isNilpotent_mul_right nil))
  rwa [zero,sub_zero] at ss

include hn per abelian in
theorem fixed_semisimple {x : L} (hx : g x = x) : (ad ℂ L x).IsSemisimple :=
  centralizer_semisimple g hn per one_ne_zero (hx.trans (one_smul ℂ x).symm)
    (fun y hy => abelian x y hx hy)

#print axioms centralizer_semisimple
#print axioms fixed_semisimple
end MonsterRoute.Periodic
