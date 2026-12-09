import MirrorVacuum

/-! Minimal tensor restriction input. No compatibility of the chosen
summand maps with the vacuum is assumed. Creation fixes both factor
embeddings after a single scalar adjustment. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module TensorProduct Canonical.Subdivision
open VOA.Classification.COne VOA.Classification.COne.LatMod VOA.LatGen.Triplet
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U E : Obj} {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The standard lattice identification at zero, rescaled to preserve
the Fock vacuum. -/
theorem lattice_unit (n : ℕ) [NeZero n] :
    ∃ f : Lattice.Lat n ≃ₗ[ℂ] Lattice.Lat n,
      f (rankOne n).vacuum = (rankOne n).vacuum ∧
      ∀ b k z, f ((rankOne n).smul b k z) =
        mode ((latticeModule n (NeZero.pos n) (0+2*((0:ℤ):ZMod n).val)).YM b) k (f z) := by
  rw [Int.cast_zero,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero]
  let T := latticeModuleZeroEquiv n (NeZero.pos n)
  let c := Units.mk0 (adjC n 0) (adjC_ne_zero n 0)
  let d := T.toLinearEquiv
  have v : d (rankOne n).vacuum = (c:ℂ) • (rankOne n).vacuum := by
    exact relabel_latP n (adjC n) 0 (adjC_ne_zero n) 1 0
  refine ⟨(LinearEquiv.smulOfUnit c).trans d.symm,d.symm_apply_eq.mpr v.symm,?_⟩
  intro b k z
  change d.symm ((c:ℂ) • _) = mode ((latticeModule n (NeZero.pos n) 0).YM b) k (d.symm ((c:ℂ) • z))
  apply d.injective
  rw [d.apply_symm_apply]
  have h := T.map_act b k (d.symm ((c:ℂ) • z))
  change d (mode ((latticeModule n (NeZero.pos n) 0).YM b) k _) =
    (rankOne n).smul b k (d _) at h
  rw [h,d.apply_symm_apply,PreVertexAlgebra.smul_smul_right]

theorem rescaled_tensor {P Q R : Type} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    (j : P ⊗[ℂ] Q →ₗ[ℂ] R) (c : ℂˣ) (x : P) (y : Q) (z : R)
    (h : j (x ⊗ₜ[ℂ] y) = (c:ℂ) • z) :
    j ((((c⁻¹:ℂˣ):ℂ) • x) ⊗ₜ[ℂ] y) = z := by
  rw [← TensorProduct.smul_tmul',map_smul,h,Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero]

structure TensorData (L : Label n → LWModule U.V) (E : Obj) (X : OrdVModule E.V M) where
  simple : E.V.IsSimple
  base : U.A →ₗ[ℂ] E.A
  lat : Lattice.Lat n →ₗ[ℂ] E.A
  stress : E.V.conformalVector = base U.V.conformalVector + lat (rankOne n).conformalVector
  states : Packet (family (U := U) L 0) E.A
  modules : Packet (family (U := U) L 1) M
  even : Restriction (U := U) L 0 states
    (fun u => mode (E.V.Y (base u))) (fun b => mode (E.V.Y (lat b)))
  odd : Restriction (U := U) L 1 modules
    (fun u k => op X k (base u)) (fun b k => op X k (lat b))
  unit : U.A ≃ₗ[ℂ] parts L 0 0
  adjoint : ∀ u k v, unit (U.V.smul u k v) =
    mode ((L (label n 0 0)).isMod.YM u) k (unit v)

namespace TensorData
variable {L : Label n → LWModule U.V} {X : OrdVModule E.V M}
    (D : TensorData (U := U) L E X)
    (d : Lattice.Lat n ≃ₗ[ℂ] Lattice.Lat n)
    (hd : ∀ b k z, d ((rankOne n).smul b k z) =
        mode ((latticeModule n (NeZero.pos n) (0+2*((0:ℤ):ZMod n).val)).YM b) k (d z))

def pair (u : U.A) (f : Lattice.Lat n) :=
  D.states.inc ((0:ℤ):ZMod n) (D.unit u ⊗ₜ[ℂ] d f)

theorem left (b k u f) : E.V.smul (D.base b) k (D.pair d u f) =
    D.pair d (U.V.smul b k u) f := by
  unfold pair
  rw [D.adjoint]
  exact (D.even.left _ b k _ _).symm

include hd in
theorem right (b k u f) : E.V.smul (D.lat b) k (D.pair d u f) =
    D.pair d u ((rankOne n).smul b k f) := by
  unfold pair
  rw [hd]
  exact D.even.right _ b k _ _

include hd in
theorem total (k u f) : E.V.smul E.V.conformalVector k (D.pair d u f) =
    D.pair d (U.V.smul U.V.conformalVector k u) f +
    D.pair d u ((rankOne n).smul (rankOne n).conformalVector k f) := by
  rw [D.stress,E.V.smul_add_left,D.left,D.right d hd]

def coeff (p : U.A →ₗ[ℂ] ℂ) (q : Lattice.Lat n →ₗ[ℂ] ℂ) :
    (family (U := U) L 0 ((0:ℤ):ZMod n) ⊗[ℂ] Lattice.Lat n) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map (p.comp D.unit.symm.toLinearMap) (q.comp d.symm.toLinearMap))

def test (p : U.A →ₗ[ℂ] ℂ) (q : Lattice.Lat n →ₗ[ℂ] ℂ) : E.A →ₗ[ℂ] ℂ :=
  (D.coeff d p q).comp (D.states.proj ((0:ℤ):ZMod n))

theorem evaluate (p q u f) : D.test d p q (D.pair d u f) = p u * q f := by
  rw [test,pair,LinearMap.comp_apply,D.states.same]
  change (TensorProduct.lid ℂ ℂ)
    (TensorProduct.map (p.comp D.unit.symm.toLinearMap) (q.comp d.symm.toLinearMap)
      (D.unit u ⊗ₜ[ℂ] d f)) = _
  simp

include hd in
theorem test_zero (p : U.A →ₗ[ℂ] ℂ) (q : Lattice.Lat n →ₗ[ℂ] ℂ) (hp : ∀ x, p (U.V.smul U.V.conformalVector 2 x) = 0)
    (hq : ∀ x, q ((rankOne n).smul (rankOne n).conformalVector 2 x) = 0) (y) :
    D.test d p q (E.V.smul E.V.conformalVector 2 y) = 0 := by
  refine D.states.by_tensor (fun x => D.test d p q (E.V.smul E.V.conformalVector 2 x) = 0)
    (by simp) (fun _ _ a b => by rw [E.V.smul_add_right,map_add,a,b,add_zero]) ?_ y
  intro j u f
  by_cases e : j = ((0:ℤ):ZMod n)
  · subst j
    obtain ⟨x,rfl⟩ := D.unit.surjective u
    obtain ⟨z,rfl⟩ := d.surjective f
    change D.test d p q (E.V.smul _ _ (D.pair d x z)) = 0
    rw [D.total d hd,map_add,D.evaluate,D.evaluate,hp,hq,zero_mul,mul_zero,add_zero]
  rw [D.stress,E.V.smul_add_left,map_add]
  have kill (t) : D.test d p q (D.states.inc j t) = 0 := by
    rw [test,LinearMap.comp_apply,D.states.other _ j (Ne.symm e),map_zero]
  exact (congrArg₂ (· + ·)
    (((congrArg (D.test d p q) (D.even.left j _ _ u f).symm)).trans (kill _))
    (((congrArg (D.test d p q) (D.even.right j _ _ u f))).trans (kill _))).trans (add_zero _)

include hd in
theorem vacuum (su : StronglyRational U.V) :
    E.V.SelfDual ∧ ∃ c : ℂˣ,
      D.pair d U.V.vacuum (rankOne n).vacuum = (c:ℂ) • E.V.vacuum := by
  have sl := V2m_stronglyRational n (NeZero.pos n)
  obtain ⟨p,hp,zp⟩ := vacuum_test su.selfDual su.toStronglyFinite.vacuum_ne_zero
  obtain ⟨q,hq,zq⟩ := vacuum_test sl.selfDual sl.toStronglyFinite.vacuum_ne_zero
  have m : D.pair d U.V.vacuum (rankOne n).vacuum ∈ E.V.grading 0 := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,Int.cast_zero,zero_smul]
    change E.V.smul E.V.conformalVector 1 _ = 0
    rw [D.total d hd,U.V.smul_vacuum_nonneg _ (by norm_num : (0:ℤ) ≤ 1),
      (rankOne n).smul_vacuum_nonneg _ (by norm_num : (0:ℤ) ≤ 1)]
    simp [pair]
  rw [E.V.vacuum_grade,Submodule.mem_span_singleton] at m
  obtain ⟨c,hc⟩ := m
  have t := D.evaluate d p q U.V.vacuum (rankOne n).vacuum
  rw [← hc,map_smul] at t
  have nz : c • D.test d p q E.V.vacuum ≠ 0 := t.symm ▸ mul_ne_zero hp hq
  have n1 : c ≠ 0 := fun h => nz (by rw [h,zero_smul])
  have n2 : D.test d p q E.V.vacuum ≠ 0 := fun h => nz (by rw [h,smul_zero])
  exact ⟨dual_of_test D.simple _ n2 (D.test_zero d hd p q zp zq),Units.mk0 c n1,hc.symm⟩

include D in
theorem extension (su : StronglyRational U.V) : Nonempty (Extension (U := U) L E X) := by
  obtain ⟨d,v,hd⟩ := lattice_unit n
  obtain ⟨dual,c,hc⟩ := D.vacuum d hd su
  have left (u) : D.pair d u (rankOne n).vacuum = (c:ℂ) • D.base u := by
    have h := D.left d u (-1) U.V.vacuum (rankOne n).vacuum
    rw [hc,E.V.smul_smul_right,E.V.smul_vacuum_neg_one,U.V.smul_vacuum_neg_one] at h
    exact h.symm
  have right (f) : D.pair d U.V.vacuum f = (c:ℂ) • D.lat f := by
    have h := D.right d hd f (-1) U.V.vacuum (rankOne n).vacuum
    rw [hc,E.V.smul_smul_right,E.V.smul_vacuum_neg_one,(rankOne n).smul_vacuum_neg_one] at h
    exact h.symm
  have cancel : Function.Injective (fun x : E.A => (c:ℂ) • x) := smul_right_injective _ c.ne_zero
  refine ⟨{
    dual := dual
    base := D.base
    lat := D.lat
    vacuum := cancel ((left _).symm.trans hc)
    stress := D.stress
    product := ?_
    grade := ?_
    states := D.states
    modules := D.modules
    even := D.even
    odd := D.odd
    unit := D.unit.trans (LinearEquiv.smulOfUnit c⁻¹)
    adjoint := ?_
    normalize := ?_
  }⟩
  · intro b k f
    apply cancel
    change (c:ℂ) • _ = (c:ℂ) • _
    rw [← right,← E.V.smul_smul_right,← right,D.right d hd]
  · intro b hb
    have m : D.pair d U.V.vacuum b ∈ E.V.grading 1 := by
      rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
      change E.V.smul E.V.conformalVector 1 _ = _
      have h := (rankOne n).L_zero_grading b hb
      change (rankOne n).smul (rankOne n).conformalVector 1 b = _ at h
      rw [D.total d hd,U.V.smul_vacuum_nonneg _ (by norm_num : (0:ℤ) ≤ 1),h,Int.cast_one,one_smul]
      simp [pair]
    rw [right] at m
    have a := (E.V.grading 1).smul_mem (c:ℂ)⁻¹ m
    rwa [inv_smul_smul₀ c.ne_zero] at a
  · intro u k x
    change ((c⁻¹:ℂˣ):ℂ) • D.unit _ = mode ((L (label n 0 0)).isMod.YM u) k
      (((c⁻¹:ℂˣ):ℂ) • D.unit x)
    rw [D.adjoint,map_smul]
  · intro u
    have e := left u
    rw [pair,v] at e
    exact rescaled_tensor (D.states.inc ((0:ℤ):ZMod n)) c (D.unit u) _ _ e

include D in
theorem one_coset (su : StronglyRational U.V) : OneCoset (U := U) L := by
  obtain ⟨a⟩ := D.extension su
  exact a.one_coset

#print axioms one_coset
end TensorData
end MonsterRoute.Reflection.Single
end
