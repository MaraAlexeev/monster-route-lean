import Membership
import VOA.Moonshine.TrialityTheta
import VOA.Moonshine.LatticeMorphRigid
import VOA.AffineGeneral.LatticeV1Simple

/-! A current-free target forces the order-two symmetry of the Leech
source up to conjugacy. The fixed algebra can therefore be put in the
same coordinates as the untwisted part of Moonshine. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.LatGen
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

private theorem reverse_charge (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
    (g : Aut (latticeVOAGen L ev pd)) (neg : ∀ a, g (hSt L a) = -hSt L a)
    (b : L.carrier) (x : LatModuleGen L) (hx : x ∈ chargeSec L b) :
    g x ∈ chargeSec L (-b) := by
  obtain ⟨q,rfl⟩ := hx
  rw [mkEα_apply]
  apply mem_chargeSec_of_coordEα
  intro c ne
  let a := c+b
  have nz : a ≠ 0 := fun h => ne (eq_neg_of_add_eq_zero_left h)
  let y := g (latStateGen L q b)
  have e := congrArg g (smul_hSt_zero_latStateGen L ev pd a q b)
  rw [g.map_smul',neg,← neg_one_smul ℂ (hSt L a),PreVertexAlgebra.smul_smul_left,neg_one_smul,map_smul] at e
  have t := congrArg (coordEα L c) e
  rw [map_neg,coordEα_smul_hSt_zero,map_smul] at t
  have z : (L.form a a : ℂ) • coordEα L c y = 0 := by
    rw [show L.form a a = L.form a c + L.form a b from map_add _ c b,Int.cast_add,add_smul]
    exact neg_eq_iff_add_eq_zero.mp t
  exact (smul_eq_zero.mp z).resolve_left (Int.cast_ne_zero.mpr (pd a nz).ne')

theorem inversion_forced {g : Aut leechVOA} (e : ExtendsFixed g V)
    (ord : orderOf g = 2) (quiet : V.grading 1 = ⊥) :
    ∃ u : Aut leechVOA, ∀ x, g (u x) = u (leechTheta x) := by
  have sq : g * g = 1 := by rw [← pow_two,← ord,pow_orderOf_eq_one]
  have neg : ∀ a, g (hSt leech a) = -hSt leech a :=
    fun a => order_two_negates e quiet sq
      (VOA.AffineGeneral.LatticeLie.hSt_mem_gradingLatGen leech a)
  obtain ⟨d,h⟩ := lift_eq_conj_theta' leech leech_even leech_posDef g neg
    (reverse_charge leech leech_even leech_posDef g neg)
  refine ⟨charAut leech d leech_even leech_posDef,fun x => ?_⟩
  change g (charLat leech d x) = charLat leech d (thetaLat leech x)
  rw [h,charLat_comp leech (-d) leech_posDef,show -d + d = 0 from neg_add_cancel d,charLat_zero leech leech_posDef]

theorem contains_plus {Y : Obj} (e : Edge leechPoint 2 (point Y)) (q : Y.quiet) :
    Nonempty (ExtendsFixed leechTheta Y.V) := by
  obtain ⟨g,ord,⟨j⟩⟩ := (Edge.both (X := pack leechVOA) e).1
  obtain ⟨u,conj⟩ := inversion_forced j ord q
  let k : Inclusion leechVOA leechVOA :=
    ⟨u.toLinearEquiv.toLinearMap,u.toLinearEquiv.injective,⟨u.map_vacuum,u.map_smul'⟩,u.map_omega⟩
  refine ⟨j.comp ((forgetFixed g).factor (k.comp (forgetFixed leechTheta)) ?_)⟩
  intro x
  have fix : leechTheta x.val = x.val := x.property _ (Subgroup.mem_zpowers _)
  exact ⟨⟨u x.val,fixed_mem g ((conj x.val).trans (congrArg u fix))⟩,rfl⟩

#print axioms inversion_forced
#print axioms contains_plus
end MonsterRoute.Canonical
