import Normal

/-! Reduce the character condition on the return along a factor cycle
to the eight pairs of simple root vectors. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.LatGen VOA.LatGen.Screen VOA.CartanLattices Alcove

def sizeE (x : E) := ∑ i, (x i).natAbs

theorem shorter (x : E) (i : Fin 8) (t : ℤ)
    (h : (0 < x i ∧ t = 1) ∨ (x i < 0 ∧ t = -1)) :
    sizeE (x - t • simple i) < sizeE x := by
  apply Finset.sum_lt_sum
  · intro j _
    change (x j - t * simple i j).natAbs ≤ (x j).natAbs
    unfold simple
    split
    · subst j; omega
    · simp
  · refine ⟨i,Finset.mem_univ _,?_⟩
    change (x i - t * simple i i).natAbs < (x i).natAbs
    rw [simple,ite_eq_left rfl,mul_one]
    omega

theorem root_induction (P : E → Prop)
    (base : ∀ i, P (simple i) ∧ P (-simple i))
    (step : ∀ a b, B a a = 2 → B b b = 2 → B a b = -1 → P a → P b → P (a+b))
    (x : E) (hx : B x x = 2) : P x := by
  induction x using WellFounded.induction (measure sizeE).wf with
  | h x ih =>
    have sum : ∑ i, x i * B x (simple i) = 2 := by
      conv_rhs => rw [← hx]; rhs; rw [← basis_sum x]
      simp only [map_sum,map_smul,smul_eq_mul]
    obtain ⟨i,hi⟩ : ∃ i, 0 < x i * B x (simple i) := by
      by_contra! z
      have t := Finset.sum_nonpos (s := Finset.univ) (fun i _ => z i)
      omega
    obtain ⟨t,ht,hp⟩ : ∃ t : ℤ, ((0 < x i ∧ t = 1) ∨ (x i < 0 ∧ t = -1)) ∧
        0 < B x (t • simple i) := by
      rcases mul_pos_iff.mp hi with p | p
      · exact ⟨1,Or.inl ⟨p.1,rfl⟩,by rw [one_smul]; exact p.2⟩
      · exact ⟨-1,Or.inr ⟨p.1,rfl⟩,by rw [neg_one_smul,map_neg]; exact neg_pos.mpr p.2⟩
    let a := t • simple i
    have ha : B a a = 2 ∧ P a := by
      rcases ht with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · simpa only [a,one_smul] using And.intro (data_simple i).1 (base i).1
      · simpa only [a,neg_one_smul] using And.intro (neg_root (data_simple i).1) (base i).2
    by_cases eq : x = a
    · exact eq.symm ▸ ha.2
    change 0 < B x a at hp
    have lb := norm_two_le (sub_ne_zero.mpr eq)
    simp only [map_sub,LinearMap.sub_apply,hx,ha.1,Alcove.sym a x] at lb
    have hb : B (x-a) (x-a) = 2 := by
      simp only [map_sub,LinearMap.sub_apply,hx,ha.1,Alcove.sym a x]; omega
    have hab : B a (x-a) = -1 := by rw [map_sub,ha.1,Alcove.sym a x]; omega
    have v := step a (x-a) ha.1 hb hab ha.2 (ih _ (shorter x i t ht) hb)
    rwa [add_sub_cancel] at v

theorem adjacent_bracket (i) (a b : E) (ha : B a a = 2) (hb : B b b = 2)
    (ab : B a b = -1) (hc : B (a+b) (a+b) = 2) :
    ⁅vec i a ha,vec i b hb⁆ =
      VOA.IntegralLattice.latticeCocycle triple (block i a) (block i b) • vec i (a+b) hc := by
  have add : block i a + block i b = block i (a+b) := by
    funext j
    change (if i = j then a else 0) + (if i = j then b else 0) = if i = j then a+b else 0
    split <;> simp
  apply Subtype.ext
  rw [bracket_val,Qscr_latChargeGen,EEVec_vacuum,block_pair,ite_eq_left rfl,ab,add]
  norm_num [vSchur_zero]
  rfl

theorem extend_eigen (i) (f p : Curr ≃ₗ⁅ℂ⁆ Curr) (d : E →+ Additive ℂˣ)
    (h : ∀ j, ∀ a ∈ ({simple j,-simple j} : Set E), ∀ ha : B a a = 2,
      f (p (vec i a ha)) = ((d a).toMul : ℂ) • p (vec i a ha)) :
    ∀ a (ha : B a a = 2), f (p (vec i a ha)) = ((d a).toMul : ℂ) • p (vec i a ha) := by
  intro x hx
  let P (a : E) := ∀ ha : B a a = 2, f (p (vec i a ha)) = ((d a).toMul : ℂ) • p (vec i a ha)
  suffices P x from this hx
  refine root_induction P (fun j => ⟨h j _ (by simp),h j _ (by simp)⟩) ?_ x hx
  intro a b ha hb ab ea eb hc
  have t : f (p ⁅vec i a ha,vec i b hb⁆) =
      ((d (a+b)).toMul : ℂ) • p ⁅vec i a ha,vec i b hb⁆ := by
    rw [p.map_lie,f.map_lie,ea ha,eb hb,smul_lie,lie_smul,map_add]
    change _ = (((d a).toMul * (d b).toMul : ℂˣ) : ℂ) • _
    rw [Units.val_mul,smul_smul]
  rw [adjacent_bracket i a b ha hb ab hc,map_smul,map_smul,smul_comm
    ((d (a+b)).toMul : ℂ)] at t
  exact smul_right_injective _ (VOA.LatGen.latticeCocycle_ne_zero triple _ _) t

#print axioms root_induction
#print axioms extend_eigen
end MonsterRoute

namespace MonsterRoute
open VOA VOA.LatGen VOA.LatGen.Screen VOA.CartanLattices Alcove

theorem double_scalar (i) (a : E) (h : B a a = 2) :
    ∃ c : ℂ, ⁅vec i a h,⁅vec i a h,vec i (-a) (neg_root h)⁆⁆ = c • vec i a h := by
  let b := block i a
  refine ⟨VOA.IntegralLattice.latticeCocycle triple b (-b) * -((triple.form b b : ℤ) : ℂ),?_⟩
  apply Subtype.ext
  have eq := LinearMap.congr_fun (zeroMode_latChargeGen triple (copies_even e8_even 3)
    (copies_pos e8_posDef 3) b) (⁅vec i a h,vec i (-a) (neg_root h)⁆ : Curr).val
  refine eq.trans ?_
  unfold b
  rw [bracket_val,block_neg,Qscr_latChargeGen_neg triple (block_norm i h),map_smul,
    Qscr_hSt triple (copies_pos e8_posDef 3),smul_smul]
  rfl

theorem reciprocal (i) (a : E) (h : B a a = 2) (f p : Curr ≃ₗ⁅ℂ⁆ Curr)
    (z w : ℂˣ)
    (hz : f (p (vec i a h)) = (z:ℂ) • p (vec i a h))
    (hw : f (p (vec i (-a) (neg_root h))) = (w:ℂ) • p (vec i (-a) (neg_root h))) :
    w = z⁻¹ := by
  let u := vec i a h
  let v := vec i (-a) (neg_root h)
  have nz : p ⁅u,⁅u,v⁆⁆ ≠ 0 := fun e => double_ne i a h (p.injective (e.trans (map_zero p).symm))
  have e : f (p ⁅u,⁅u,v⁆⁆) = (z:ℂ) • p ⁅u,⁅u,v⁆⁆ := by
    obtain ⟨c,hc⟩ := double_scalar i a h
    unfold u v
    rw [hc,map_smul,map_smul,hz,smul_comm c]
  have t : f (p ⁅u,⁅u,v⁆⁆) = ((z:ℂ) * ((z:ℂ) * (w:ℂ))) • p ⁅u,⁅u,v⁆⁆ := by
    unfold u v
    rw [p.map_lie,p.map_lie,f.map_lie,f.map_lie,hz,hw,smul_lie,smul_lie,lie_smul,lie_smul,lie_smul,smul_smul,smul_smul,mul_assoc]
  have q := smul_left_injective ℂ nz (t.symm.trans e)
  have one : z*w = 1 := Units.ext (by
    rw [Units.val_mul,Units.val_one]
    exact mul_left_cancel₀ z.ne_zero (q.trans (mul_one _).symm))
  exact eq_inv_of_mul_eq_one_right one

def rootCharacter (z : Fin 8 → ℂˣ) : E →+ Additive ℂˣ where
  toFun x := ∑ j, x j • Additive.ofMul (z j)
  map_zero' := by simp
  map_add' := by intro a b; simp [add_zsmul,Finset.sum_add_distrib]

theorem rootCharacter_simple (z : Fin 8 → ℂˣ) (j) :
    rootCharacter z (simple j) = Additive.ofMul (z j) := by
  simp [rootCharacter,simple,ite_smul]

/-- In Lie coordinates the return need only preserve the sixteen simple
root lines of one block. No compatibility among the scalars is assumed. -/
def SimpleReturn (i : Fin 3) (f p : Curr ≃ₗ⁅ℂ⁆ Curr) : Prop :=
  ∀ j, ∃ z w : ℂˣ,
    f (p (vec i (simple j) (data_simple j).1)) =
      (z:ℂ) • p (vec i (simple j) (data_simple j).1) ∧
    f (p (vec i (-simple j) (neg_root (data_simple j).1))) =
      (w:ℂ) • p (vec i (-simple j) (neg_root (data_simple j).1))

theorem return_character (i : Fin 3) (f p : Curr ≃ₗ⁅ℂ⁆ Curr) (h : SimpleReturn i f p) :
    ∃ d : E →+ Additive ℂˣ, ∀ a (ha : B a a = 2),
      f (p (vec i a ha)) = ((d a).toMul : ℂ) • p (vec i a ha) := by
  unfold SimpleReturn at h
  choose z w hz hw using h
  refine ⟨rootCharacter z,extend_eigen i f p _ ?_⟩
  intro j a ha _
  rcases ha with rfl | ha
  · rw [rootCharacter_simple]; exact hz j
  · change a = -simple j at ha
    subst a
    rw [map_neg,rootCharacter_simple]
    have eq := reciprocal i _ (data_simple j).1 f p _ _ (hz j) (hw j)
    exact (hw j).trans (by rw [eq]; rfl)

theorem cycle_from_lines (g : Aut (start 3)) (r : ℕ) (hr : 0 < r)
    (axis : Fin r → Fin 3) (p : Curr ≃ₗ⁅ℂ⁆ Curr) (inj : Function.Injective axis)
    (divides : r ∣ orderOf g)
    (moves : ∀ a (ha : B a a = 2) (j : Fin r),
      (act g ^ j.val) (p (vec (axis ⟨0,hr⟩) a ha)) = p (vec (axis j) a ha))
    (lines : SimpleReturn (axis ⟨0,hr⟩) (currentAction (g^r)) p) : RootCycle g := by
  obtain ⟨d,hd⟩ := return_character _ _ _ lines
  refine ⟨r,hr,axis,p,d,inj,divides,fun a ha => ⟨moves a ha,?_⟩⟩
  exact (Subtype.ext (current_power g r _) : (act g ^ r) _ = currentAction (g^r) _).trans (hd a ha)

#print axioms cycle_from_lines
end MonsterRoute
