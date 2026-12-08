import Characters

/-! Reduction to a Lie normal form on one cycle. We only ask how the
automorphism moves root states in suitable Lie coordinates. Orthogonality,
the separating functional, the finite character logarithm and the period
bound are consequences, including when the cycle permutes factors. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.LatGen VOA.LatGen.Screen VOA.CartanLattices Alcove
abbrev Curr := ↥((start 3).grading 1)
abbrev act (g : Aut (start 3)) := (currentAction g).toLieHom.toLinearMap
def block (i : Fin 3) (a : E) : triple.carrier := fun j => if i = j then a else 0

theorem block_pair (i j : Fin 3) (a b : E) :
    triple.form (block i a) (block j b) = if i = j then B a b else 0 := by
  change (∑ k, B (if i = k then a else 0) (if j = k then b else 0)) = _
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
    by_cases h : i = j
    · subst j; simp
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero]
  · intro k _ h; rw [ite_eq_right (Ne.symm h),map_zero]; rfl
  · simp

theorem block_neg (i) (a : E) : block i (-a) = -block i a := by
  funext j
  change (if i = j then -a else 0) = -(if i = j then a else 0)
  split <;> simp

theorem block_norm (i) {a : E} (h : B a a = 2) : triple.form (block i a) (block i a) = 2 := by
  rw [block_pair,ite_eq_left rfl,h]

def vec (i : Fin 3) (a : E) (h : B a a = 2) : Curr :=
  ⟨latChargeGen triple (block i a),latChargeGen_mem_grading_one triple
    (copies_even e8_even 3) (copies_pos e8_posDef 3) (block_norm i h)⟩

theorem vec_ne (i) (a : E) (h : B a a = 2) : vec i a h ≠ 0 :=
  fun z => state_ne triple one_ne_zero (block i a) (congrArg Subtype.val z)

theorem neg_root {a : E} (h : B a a = 2) : B (-a) (-a) = 2 := by simp [h]

theorem bracket_val (i j) (a b : E) (ha : B a a = 2) (hb : B b b = 2) :
    (⁅vec i a ha,vec j b hb⁆ : Curr).val =
      Qscr triple (block i a) (latChargeGen triple (block j b)) := by
  exact LinearMap.congr_fun (zeroMode_latChargeGen triple (copies_even e8_even 3)
    (copies_pos e8_posDef 3) (block i a)) _

theorem different {i j} (ne : i ≠ j) (a b : E) (ha : B a a = 2) (hb : B b b = 2) :
    ⁅vec i a ha,vec j b hb⁆ = 0 := by
  apply Subtype.ext
  rw [bracket_val,Qscr_latChargeGen_of_nonneg triple (by rw [block_pair,ite_eq_right ne])]; rfl

theorem double_ne (i) (a : E) (h : B a a = 2) :
    ⁅vec i a h,⁅vec i a h,vec i (-a) (neg_root h)⁆⁆ ≠ 0 := by
  intro zero
  have t := congrArg Subtype.val zero
  let b := block i a
  have eq := LinearMap.congr_fun (zeroMode_latChargeGen triple (copies_even e8_even 3)
    (copies_pos e8_posDef 3) b) (⁅vec i a h,vec i (-a) (neg_root h)⁆ : Curr).val
  have z := eq.symm.trans t
  unfold b at z
  rw [bracket_val,block_neg,Qscr_latChargeGen_neg triple (block_norm i h),map_smul,
    Qscr_hSt triple (copies_pos e8_posDef 3),block_norm i h] at z
  exact (smul_ne_zero (VOA.LatGen.latticeCocycle_ne_zero triple _ _)
    (smul_ne_zero (by norm_num : -((2:ℤ):ℂ) ≠ 0) (state_ne triple one_ne_zero _))) z

/-- A single factor cycle in Lie coordinates. The first r-1 transitions
transport the chosen root vectors and the return multiplies by a character. -/
def RootCycle (g : Aut (start 3)) :=
  ∃ (r : ℕ) (hr : 0 < r) (axis : Fin r → Fin 3) (p : Curr ≃ₗ⁅ℂ⁆ Curr)
    (d : E →+ Additive ℂˣ), Function.Injective axis ∧ r ∣ orderOf g ∧
    ∀ (a : E) (h : B a a = 2),
      let x := p (vec (axis ⟨0,hr⟩) a h)
      (∀ i : Fin r, (act g ^ i.val) x = p (vec (axis i) a h)) ∧
      (act g ^ r) x = ((d a).toMul : ℂ) • x

theorem detect (x : Curr) (ne : x ≠ 0) : ∃ q : Curr →ₗ[ℂ] ℂ, q x ≠ 0 := by
  let b := Module.Free.chooseBasis ℂ Curr
  by_contra! h
  exact ne (b.repr.injective (by rw [map_zero]; exact Finsupp.ext (fun i => h (b.coord i))))

theorem separated_axes {r : ℕ} (hr : 0 < r) (axis : Fin r → Fin 3) (inj : Function.Injective axis)
    (p : Curr ≃ₗ⁅ℂ⁆ Curr) (a : E) (h : B a a = 2) (f : Module.End ℂ Curr)
    (u v : Curr) (hu : ∀ i : Fin r, (f ^ i.val) u = p (vec (axis i) a h))
    (hv : ∀ i : Fin r, (f ^ i.val) v = p (vec (axis i) (-a) (neg_root h))) :
    Separated f r u v := by
  let o : Fin r := ⟨0,hr⟩
  let x := vec (axis o) a h
  obtain ⟨q,hq⟩ := detect _ (double_ne (axis o) a h)
  let read := q.comp ((LieAlgebra.ad ℂ Curr x).comp p.symm.toLieHom.toLinearMap)
  have eval (y z : Curr) : read ⁅p y,p z⁆ = q ⁅x,⁅y,z⁆⁆ := by
    rw [← p.map_lie]
    change q ⁅x,p.symm (p ⁅y,z⁆)⁆ = _
    rw [p.symm_apply_apply]
  have u0 : u = p (vec (axis o) a h) := by simpa [o] using hu o
  have v0 : v = p (vec (axis o) (-a) (neg_root h)) := by simpa [o] using hv o
  refine ⟨read,by rw [u0,v0,eval]; exact hq,?_⟩
  intro i hi j hj ne
  let s : Fin r := ⟨i,hi⟩
  let t : Fin r := ⟨j,hj⟩
  change read ⁅(f^s.val) u,(f^t.val) v⁆ = 0
  rw [hu,hv,eval]
  by_cases same : axis s = axis t
  · have st := inj same
    have diff : axis o ≠ axis s := by
      intro e
      have m : 0 = i := congrArg Fin.val (inj e)
      have n : i = j := congrArg Fin.val st
      omega
    rw [← same,show x = vec (axis o) a h from rfl,leibniz_lie,
      different diff,different diff,zero_lie,lie_zero,add_zero,map_zero]
  · rw [different same,lie_zero,map_zero]

/-- Only the return character and separation of the intermediate
brackets matter. Transport within other components may change coordinates. -/
theorem toral_of_return {g : Aut (start 3)} (pos : 0 < orderOf g)
    (r : ℕ) (hr : 0 < r) (divides : r ∣ orderOf g) (i₀ : Fin 3)
    (p : Curr ≃ₗ⁅ℂ⁆ Curr) (d : E →+ Additive ℂˣ)
    (moves : ∀ a h, (act g ^ r) (p (vec i₀ a h)) =
      ((d a).toMul : ℂ) • p (vec i₀ a h))
    (sep : ∀ a h, Separated (act g) r (p (vec i₀ a h)) (p (vec i₀ (-a) (neg_root h)))) :
    ToralCycle g := by
  obtain ⟨k,hk⟩ := divides
  have pk : 0 < k := Nat.pos_of_ne_zero (fun z => pos.ne' (hk.trans (by rw [z,mul_zero])))
  have torsion (i) : (d (simple i)).toMul ^ k = 1 := by
    let x := p (vec i₀ (simple i) (data_simple i).1)
    let t := ((d (simple i)).toMul : ℂ)
    have eig : (act g ^ r) x = t • x := moves _ (data_simple i).1
    have pow (m : ℕ) : ((act g ^ r)^m) x = t^m • x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',Module.End.mul_apply,ih,map_smul,eig,smul_smul,pow_succ]
    have per : (act g ^ orderOf g) x = x := by
      apply Subtype.ext
      rw [show act g = (currentAction g).toLieHom.toLinearMap from rfl,current_power,pow_orderOf_eq_one]
      rfl
    rw [hk,pow_mul,pow] at per
    have nx : x ≠ 0 := fun e => vec_ne _ _ _ (p.injective (e.trans (map_zero p).symm))
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact smul_left_injective ℂ nx (per.trans (one_smul ℂ x).symm)
  obtain ⟨z,w,hz,hd⟩ := logarithm d k pk torsion
  subst d
  refine ⟨r,k,w,z,hr,pk,by rw [hk],hz,?_⟩
  intro a h
  refine ⟨_,_,sep a h,moves a h,?_⟩
  rw [← map_neg]
  exact moves _ (neg_root h)

theorem root_cycle_toral {g : Aut (start 3)} (pos : 0 < orderOf g) (c : RootCycle g) :
    ToralCycle g := by
  obtain ⟨r,hr,axis,p,d,inj,divides,moves⟩ := c
  apply toral_of_return pos r hr divides (axis ⟨0,hr⟩) p d (fun a h => (moves a h).2)
  exact fun a h => separated_axes hr axis inj p a h (act g) _ _
    (moves a h).1 (moves _ (neg_root h)).1

#print axioms root_cycle_toral
end MonsterRoute
