import ShiftRealization

/-! Right translation in the twisted lattice group algebra. The cocycle
is on the right so that a left exponential acting before translation
has the same scalar as one acting afterwards. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open VOA.IntegralLattice
open scoped TensorProduct
variable (L : VOA.IntegralLattice.{0})

def move (a : L.carrier) (c : L.carrier → ℂ) :
    End ℂ (LatModuleGen L) :=
  TensorProduct.map LinearMap.id
    (Finsupp.linearCombination ℂ (fun b => c b • eGen L (b+a)))

theorem move_state (a : L.carrier) (c : L.carrier → ℂ) (p b) :
    move L a c (latStateGen L p b) = c b • latStateGen L p (b+a) := by
  rw [move,latStateGen,TensorProduct.map_tmul,eGen,Finsupp.linearCombination_single,
    one_smul,TensorProduct.tmul_smul]
  rfl

theorem move_coord (a : L.carrier) (c : L.carrier → ℂ) (b v) :
    coordEα L (b+a) (move L a c v) = c b • coordEα L b v := by
  suffices (coordEα L (b+a)).comp (move L a c) = c b • coordEα L b from
    LinearMap.congr_fun this v
  refine LinearMap.ext_on_range (latStateGen_span L) fun ⟨p,d⟩ => ?_
  rw [LinearMap.comp_apply,move_state,map_smul,LinearMap.smul_apply,
    coordEα_latStateGen,coordEα_latStateGen]
  by_cases h : b = d
  · subst b; simp
  · simp [h,show b+a ≠ d+a from fun e => h (add_right_cancel e)]

def translate (a : L.carrier) : LatModuleGen L ≃ₗ[ℂ] LatModuleGen L :=
  LinearEquiv.ofLinearMap
    (move L a (fun b => latticeCocycle L b a))
    (move L (-a) (fun b => (latticeCocycle L (b-a) a)⁻¹))
    (by
      refine LinearMap.ext_on_range (latStateGen_span L) fun ⟨p,b⟩ => ?_
      simp only [LinearMap.comp_apply,move_state,map_smul,LinearMap.id_apply,smul_smul,
        ← sub_eq_add_neg,sub_add_cancel]
      rw [inv_mul_cancel₀ (latticeCocycle_ne_zero _ _ _),one_smul])
    (by
      refine LinearMap.ext_on_range (latStateGen_span L) fun ⟨p,b⟩ => ?_
      simp only [LinearMap.comp_apply,move_state,map_smul,LinearMap.id_apply,smul_smul,
        add_sub_cancel_right,add_neg_cancel_right]
      rw [mul_inv_cancel₀ (latticeCocycle_ne_zero _ _ _),one_smul])

theorem translate_coord (a b : L.carrier) (v) :
    coordEα L (b+a) (translate L a v) = latticeCocycle L b a • coordEα L b v :=
  move_coord L a _ b v

theorem translate_exp (a b : L.carrier) (t : ℤ) (v) :
    translate L a (Yeαvec L b t v) =
      Yeαvec L b (t + L.form b a) (translate L a v) := by
  change move L a (fun d => latticeCocycle L d a) _ = _
  suffices (move L a (fun d => latticeCocycle L d a)).comp (Yeαvec L b t) =
      (Yeαvec L b (t + L.form b a)).comp (move L a (fun d => latticeCocycle L d a)) from
    LinearMap.congr_fun this v
  refine LinearMap.ext_on_range (latStateGen_span L) fun ⟨p,d⟩ => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Yeαvec_tmul,map_smul,move_state,
    move_state,map_smul,Yeαvec_tmul,smul_smul,smul_smul,latticeCocycle_cocycleLaw,
    map_add,add_sub_add_right_eq_sub,add_assoc]

#print axioms translate
#print axioms translate_exp
end MonsterRoute.Neighbour
