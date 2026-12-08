import LatticeCopies
import VOA.Moonshine.TrialityTheta
import VOA.Moonshine.LatticeMorphRigid
import VOA.AffineGeneral.LatticeV1Simple
import VOA.Classification.COne.LatticeSimple

/-! Verify the lattice identities used in the module proof on LeanVOA's
actual fields. Only the integral duality hypothesis depends on the lattice. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.IntegralLattice VOA.LatGen HeisenbergN VOA.Classification.COne
open scoped TensorProduct
variable (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
local notation "W" => latticeVOAGen L ev pd

theorem lattice_nonzero_mode (a b : L.carrier) (q : FockN (rank L)) (i : ℤ) (ne : i ≠ 0) :
    (W).smul (hSt L a) i (latStateGen L q b) = latStateGen L (chargeOsc L a i q) b := by
  rw [hSt_eq_sum,smul_sum_left,chargeOsc_eq_sum,LinearMap.coe_sum,Finset.sum_apply]
  unfold latStateGen
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PreVertexAlgebra.smul_smul_left,LinearMap.smul_apply,← TensorProduct.smul_tmul']
  congr 1
  change mode (YfullGen L ev pd (wordStateLatGen L [(0,j)] 0)) i _ = _
  rw [YfullGen_word,BgA.YwordLatGen_singleton,genFieldLatGen_zero,mode_apply,
    alphaLatGen_apply,ite_eq_right (by omega),add_zero,currentN_apply,
    show -(-i-1)-1 = i by ring,LinearMap.rTensor_tmul]

theorem lattice_current_pair (a b : L.carrier) (i : ℤ) (hi : 0 ≤ i) :
    (W).smul (hSt L a) i (hSt L b) =
      if i = 1 then (L.form a b : ℂ) • (W).vacuum else 0 := by
  rcases eq_or_lt_of_le hi with rfl|p
  · rw [show hSt L b = latStateGen L (vSchur L b 1) 0 from rfl,smul_hSt_zero_latStateGen]
    simp
  rw [show hSt L b = latStateGen L (vSchur L b 1) 0 from rfl,lattice_nonzero_mode L ev pd _ _ _ _ p.ne']
  have e := WpC2.chargeOsc_vSchur L pd b a i.toNat 1 (by omega)
  rw [Int.toNat_of_nonneg hi,L.isSymm.eq b a] at e
  rw [e]
  by_cases h : i = 1
  · subst i
    rw [ite_eq_left (by decide),ite_eq_left rfl,show 1 - (1:ℤ).toNat = 0 from rfl,
      vSchur_zero,latStateGen,← TensorProduct.smul_tmul']
    rfl
  rw [ite_eq_right (by omega),ite_eq_right h,latStateGen,TensorProduct.zero_tmul]

private theorem shift_derivative (a : L.carrier) :
    (W).smul (latChargeGen L a) (-2) (W).vacuum = (W).smul (hSt L a) (-1) (latChargeGen L a) := by
  change mode (YfullGen L ev pd (wordStateLatGen L [] a)) (-2)
    (latStateGen L (vacuumN _) 0) = (W).smul _ _ (latStateGen L (vacuumN _) a)
  rw [lattice_nonzero_mode L ev pd _ _ _ _ (by decide),YfullGen_word,YwordLatGen_nil,
    mode_apply,Yeαvec_tmul,EEVec_vacuum,map_zero,latticeCocycle_zero_right,one_smul,add_zero]
  norm_num
  have h := chargeOsc_neg_eq_mulLeft_vVar L a 0
  norm_num at h
  rw [WpC2.vSchur_one',h,LinearMap.mulLeft_apply,vacuumN,mul_one]

private theorem squares {A ι : Type} [AddCommGroup A] [Module ℂ A]
    (V : VertexOperatorAlgebra A) (h : ι → A) {x y : A}
    (hx : x ∈ Submodule.span ℂ (Set.range h)) (hy : y ∈ Submodule.span ℂ (Set.range h)) :
    V.smul x (-1) y ∈ Submodule.span ℂ {v | ∃ i j, v = V.smul (h i) (-1) (h j)} := by
  induction hx using Submodule.span_induction with
  | zero => rw [PreVertexAlgebra.smul_zero_left]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [PreVertexAlgebra.smul_add_left]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [PreVertexAlgebra.smul_smul_left]; exact Submodule.smul_mem _ c a
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [PreVertexAlgebra.smul_zero_right]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [PreVertexAlgebra.smul_add_right]; exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [PreVertexAlgebra.smul_smul_right]; exact Submodule.smul_mem _ c a
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨i,j,rfl⟩

set_option maxHeartbeats 1200000 in
def concreteData (perfect : ∀ f : L.carrier →ₗ[ℤ] ℤ, ∃ y, ∀ x, L.form x y = f x) :
    LatticeData W L where
  pos := pd
  perfect := perfect
  h := ⟨⟨hSt L,hSt_zero L⟩,hSt_add L⟩
  grade := VOA.AffineGeneral.LatticeLie.hSt_mem_gradingLatGen L
  hh := lattice_current_pair L ev pd
  e := latChargeGen L
  high a b := by
    constructor
    · intro i hi
      change (W).smul (hSt L a) i (latStateGen L (vacuumN _) b) = 0
      rw [lattice_nonzero_mode L ev pd _ _ _ _ hi.ne',chargeOsc_vacuum L a i hi.le,
        latStateGen,TensorProduct.zero_tmul]
    · exact smul_hSt_zero_latStateGen L ev pd a _ b
  tr := shift_derivative L ev pd
  opposite a := by
    refine ⟨-(L.form a (-a))-1,latticeCocycle L a (-a),LatMod.latticeCocycle_ne_zero _ _ _,?_,?_⟩
    · rw [smul_latChargeGen,add_neg_cancel]
      rfl
    · intro i hi
      change mode (YfullGen L ev pd (wordStateLatGen L [] a)) _
        (latStateGen L (vacuumN _) (-a)) = 0
      rw [YfullGen_word,YwordLatGen_nil,mode_apply,Yeαvec_tmul,EEVec_vacuum,
        ite_eq_right (by omega),latStateGen,TensorProduct.zero_tmul,smul_zero]
  omega_mem := by
    change omegaLatGen L ∈ Submodule.span ℂ {v | ∃ a b, v = (W).smul (hSt L a) (-1) (hSt L b)}
    rw [LatMod.omegaLatGen_eq_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have m := heisSt_mem_span_hSt L pd i
    have t := squares W (hSt L) m m
    rw [show (-1 : ℤ) = -(↑(0 : ℕ) : ℤ) - 1 from rfl,smul_heisSt] at t
    exact t

theorem unimodular_modules (perfect : ∀ f : L.carrier →ₗ[ℤ] ℤ, ∃ y, ∀ x, L.form x y = f x) :
    AdmissiblyRational W ∧ Holomorphic W :=
  (concreteData L ev pd perfect).module_properties (latticeVOAGen_isSimple L ev pd)

#print axioms unimodular_modules
end MonsterRoute.Canonical
