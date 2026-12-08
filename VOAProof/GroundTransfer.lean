import GroundRead

/-! Every linear relation between ground operators in the explicit twist
holds in any other positive twist, even across different charges. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.LatGen VOA.Moonshine VOA.IntegralLattice HeisenbergN Module
open scoped TensorProduct
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
local notation "L" => leech
local notation "V" => leechVOA
local notation "e" => latChargeGen leech
local notation "bigr" => bigradα leech
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "word" => wordStateLatGen leech
local notation "deg" => wordDegLatGen leech
open VOA.Moonshine.Extraspecial VOA.Moonshine.LatticeTwisted VOA.TwistedHeisenberg VOA.TwistedSector
local notation "U" => leechTwistedModule
local notation "G" => (leechTwistedModule.weight (3/2))
local notation "D" => alg (cocMat leech)
local notation "R" => (Fin leech.bRank → ZMod 2)
set_option backward.isDefEq.respectTransparency false

theorem Relation.residue {N : Type} [AddCommGroup N] [Module ℂ N]
    {Z : ℤ → LatModuleGen L →ₗ[ℂ] N} (h : Relation leechTheta Z)
    (nz : ∀ a, groundValue Z a ≠ 0) {a b} (eq : red L a = red L b) :
    groundValue Z a ∈ ℂ ∙ groundValue Z b := by
  obtain ⟨c,hc⟩ := (red_eq_zero_iff L (b-a)).mp (by rw [map_sub,eq,sub_self])
  have t := h.same_coset nz c (a+c)
  rw [show -c+(a+c) = a by abel,show c+(a+c) = b by
    rw [two_nsmul] at hc
    calc c+(a+c) = a+(c+c) := by abel
         _ = b := by rw [← hc]; abel] at t
  exact t

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  (T : TwistedModule leechTheta 2 M) {w : ℂ}

def together (w : ℂ) (d : ℤ) := (zeroMode U (3/2) d).prod (zeroMode T w d)

theorem joint (low : Bottom T w) : Relation leechTheta (together T w) :=
  (relation U theta_sq known_bottom).prod (relation T theta_sq low)

theorem joint_ne (w : ℂ) (a) : groundValue (together T w) a ≠ 0 :=
  fun eq => known_ne a (congrArg Prod.fst eq)

theorem ground_graph (low : Bottom T w) :
    ∃ F : End ℂ G →ₗ[ℂ] End ℂ (T.weight w),
      ∀ a, F (groundValue (zeroMode U (3/2)) a) = groundValue (zeroMode T w) a := by
  classical
  choose rep hr using red_surjective L
  let f : D →ₗ[ℂ] End ℂ (T.weight w) := (algBasis (cocMat L)).constr ℂ
    (fun r => (factor (rep r))⁻¹ • groundValue (zeroMode T w) (rep r))
  let F := f.comp decode
  have ok (r) : F (groundValue (zeroMode U (3/2)) (rep r)) =
      groundValue (zeroMode T w) (rep r) := by
    rw [show F = f.comp decode from rfl,LinearMap.comp_apply,decode_charge,hr,map_smul]
    simp only [f,Basis.constr_basis,smul_inv_smul₀ (factor_ne _)]
  refine ⟨F,fun a => ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    ((joint T low).residue (joint_ne T w) (hr (red L a)).symm)
  have first : c • groundValue (zeroMode U (3/2)) (rep (red L a)) =
      groundValue (zeroMode U (3/2)) a := congrArg Prod.fst hc
  rw [← first,map_smul,ok]
  exact congrArg Prod.snd hc

theorem off_index {d u} (hu : u ∈ (V).grading d) (k : ℤ) (ne : k ≠ 2*d-2) (v : ℂ) :
    topMode T v k u = 0 := by
  apply LinearMap.ext
  intro x
  apply off_projection T (shifts T theta_sq hu x.property k)
  intro eq
  apply ne
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination -2 * eq

theorem transfer (low : Bottom T w) :
    ∃ F : End ℂ G →ₗ[ℂ] End ℂ (T.weight w),
      ∀ u k, F (topMode U (3/2) k u) = topMode T w k u := by
  obtain ⟨F,hF⟩ := ground_graph T low
  let S : Submodule ℂ (End ℂ G × End ℂ (T.weight w)) :=
    LinearMap.ker ((F.comp (LinearMap.fst ℂ _ _)) - LinearMap.snd ℂ _ _)
  have mem (x y) : (x,y) ∈ S ↔ F x = y := by
    change F x - y = 0 ↔ _
    exact sub_eq_zero
  refine ⟨F,fun u k => ?_⟩
  have total : u ∈ ⨆ p, bigr p := by rw [bigradα_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (bigr) (motive := fun x =>
    F (topMode U (3/2) k x) = topMode T w k x) total ?_ (by simp)
    (fun x y hx hy => by rw [map_add,map_add,map_add,hx,hy])
  rintro ⟨s,a⟩ x hx
  have grade : x ∈ (V).grading (s+wt a) := bigradα_le_gradingLatGen L s a hx
  by_cases eq : k = 2*(s+wt a)-2
  · subst k
    exact (mem _ _).mp ((joint T low).charge a S ((mem _ _).mpr (hF a)) s hx)
  · rw [off_index T grade _ eq,off_index U grade _ eq,map_zero]

#print axioms transfer
end MonsterRoute.Twist
