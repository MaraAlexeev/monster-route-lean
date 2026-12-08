import Heisenberg24

/-! Count the weight-two Heisenberg highest-weight space in the abelian
branch. Only oscillator commutation, CFT grading and the character are
needed. Identifying individual momenta with Leech vectors needs more. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

/-- The joint kernel of all positive current modes in weight two. -/
def ground : Submodule ℂ (V.grading 2) where
  carrier := {x | ∀ (u : V.grading 1) (n : ℤ), 0 < n → V.smul u n x.val = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy u n hn => by
    rw [Submodule.coe_add,PreVertexAlgebra.smul_add_right,hx u n hn,hy u n hn,add_zero]
  smul_mem' := fun c _ hx u n hn => by
    rw [Submodule.coe_smul_of_tower,PreVertexAlgebra.smul_smul_right,hx u n hn,smul_zero]

abbrev Pairs := {p : Axis × Axis // p.1 ≤ p.2}
abbrev Slots := Axis ⊕ Pairs

variable {V} (F : Frame V)

def Frame.read : V.grading 2 →ₗ[ℂ] (Slots → ℂ) :=
  LinearMap.pi fun s => match s with
  | .inl i => F.value.comp ((mode (V.Y (F.b i)) 2).comp (V.grading 2).subtype)
  | .inr p => F.value.comp ((mode (V.Y (F.b p.val.1)) 1).comp
      ((mode (V.Y (F.b p.val.2)) 1).comp (V.grading 2).subtype))

private def fieldAt (n : ℤ) (x : A) : V.grading 1 →ₗ[ℂ] A where
  toFun u := V.smul u n x
  map_add' _ _ := V.smul_add_left _ _ _ _
  map_smul' _ _ := V.smul_smul_left _ _ _ _

theorem Frame.kernel : LinearMap.ker F.read = ground V := by
  ext x
  constructor
  · intro mem
    have e : F.read x = 0 := mem
    have one (i j : Axis) :
        F.value (V.smul (F.b i) 1 (V.smul (F.b j) 1 x)) = 0 := by
      rcases le_total i j with ij | ji
      · exact congrFun e (.inr ⟨(i,j),ij⟩)
      have t := F.oscillator (F.b i) (F.b j) 1 1 x
      rw [ite_eq_right (by decide),sub_eq_zero] at t
      rw [t]
      exact congrFun e (.inr ⟨(j,i),ji⟩)
    intro u n hn
    change fieldAt (V := V) n x.val u = 0
    apply F.on_basis
    intro i
    change V.smul (F.b i) n x = 0
    have m := V.smul_mem_grading (F.b i).property x.property n
    by_cases a : n = 1
    · subst n
      rw [show (1:ℤ)+2-1-1 = 1 by decide] at m
      apply congrArg Subtype.val (show (⟨_,m⟩ : V.grading 1) = 0 from F.detect _ ?_)
      intro j
      have t := one j i
      change F.value (V.smul (F.b j) 1 (⟨_,m⟩ : V.grading 1).val) = 0 at t
      rw [F.pair,map_smul,F.unit,smul_eq_mul,mul_one] at t
      exact t
    by_cases b : n = 2
    · subst n
      rw [show (1:ℤ)+2-2-1 = 0 by decide] at m
      obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
      have z : F.value (V.smul (F.b i) 2 x) = 0 := congrFun e (.inl i)
      rw [← h,map_smul,F.unit,smul_eq_mul,mul_one] at z
      rw [← h,z,zero_smul]
    rwa [V.positivity _ (by omega),Submodule.mem_bot] at m
  · intro hx
    rw [LinearMap.mem_ker]
    funext s
    cases s with
    | inl i =>
      change F.value (V.smul (F.b i) 2 x) = 0
      rw [hx _ _ (by decide),map_zero]
    | inr p =>
      change F.value (V.smul _ 1 (V.smul (F.b p.val.2) 1 x)) = 0
      rw [hx _ _ (by decide),PreVertexAlgebra.smul_zero_right,map_zero]

def Frame.create : Slots → V.grading 2
  | .inl i => ⟨V.smul (F.d i) (-2) V.vacuum,by
      have t := V.smul_mem_grading (F.d i).property V.vacuum_mem (-2)
      rwa [show (1:ℤ)+0-(-2)-1 = 2 by decide] at t⟩
  | .inr p => ⟨V.smul (F.d p.val.1) (-1) (F.d p.val.2),by
      have t := V.smul_mem_grading (F.d p.val.1).property (F.d p.val.2).property (-1)
      rwa [show (1:ℤ)+1-(-1)-1 = 2 by decide] at t⟩

def diagonalFactor : Slots → ℂ
  | .inl _ => 2
  | .inr p => if p.val.1 = p.val.2 then 2 else 1

private theorem Frame.single_read (u v : V.grading 1) (n : ℤ) (hn : 0 < n) :
    V.smul u n (V.smul v (-2) V.vacuum) =
      if n = 2 then (2 * F.p u v) • V.vacuum else 0 := by
  have t := F.oscillator u v n (-2) V.vacuum
  rw [V.smul_vacuum_nonneg _ hn.le,PreVertexAlgebra.smul_zero_right,sub_zero] at t
  rw [t]
  by_cases e : n = 2
  · subst n; norm_num
  · rw [ite_eq_right (by omega),ite_eq_right e]

private theorem Frame.double_read (u v w : V.grading 1) :
    V.smul u 1 (V.smul v (-1) w) = F.p u v • w.val + F.p u w • v.val := by
  have t := F.oscillator u v 1 (-1) w
  rw [ite_eq_left (by decide),Int.cast_one,one_mul,F.pair,PreVertexAlgebra.smul_smul_right,
    PreVertexAlgebra.smul_vacuum_neg_one] at t
  exact sub_eq_iff_eq_add.mp t

theorem Frame.read_create (s t : Slots) :
    F.read (F.create s) t = if t = s then diagonalFactor s else 0 := by
  rcases s with i | ⟨⟨i,j⟩,ij⟩ <;> rcases t with k | ⟨⟨k,l⟩,kl⟩
  · change F.value (V.smul (F.b k) 2 (V.smul (F.d i) (-2) V.vacuum)) = _
    rw [F.single_read _ _ _ (by decide),ite_eq_left rfl,map_smul,F.unit,F.dual]
    by_cases e : k = i <;> simp [e,diagonalFactor]
  · change F.value (V.smul (F.b k) 1 (V.smul (F.b l) 1 (V.smul (F.d i) (-2) V.vacuum))) = _
    rw [F.single_read _ _ _ (by decide),ite_eq_right (by decide),PreVertexAlgebra.smul_zero_right,map_zero]
    simp
  · change F.value (V.smul (F.b k) 2 (V.smul (F.d i) (-1) (F.d j))) = _
    have t := F.oscillator (F.b k) (F.d i) 2 (-1) (F.d j)
    have z := V.smul_mem_grading (F.b k).property (F.d j).property 2
    rw [V.positivity _ (by decide),Submodule.mem_bot] at z
    rw [z,PreVertexAlgebra.smul_zero_right,sub_zero,ite_eq_right (by decide)] at t
    rw [t,map_zero]; simp
  · change F.value (V.smul (F.b k) 1 (V.smul (F.b l) 1 (V.smul (F.d i) (-1) (F.d j)))) = _
    rw [F.double_read,PreVertexAlgebra.smul_add_right,PreVertexAlgebra.smul_smul_right,
      PreVertexAlgebra.smul_smul_right,F.pair,F.pair]
    simp only [map_add,map_smul,F.unit,F.dual,smul_eq_mul,mul_one,Sum.inr.injEq,
      Subtype.mk.injEq,Prod.mk.injEq,diagonalFactor]
    change i ≤ j at ij
    change k ≤ l at kl
    split_ifs <;> norm_num <;> grind

theorem Frame.onto : Function.Surjective F.read := by
  intro f
  refine ⟨∑ s, (f s / diagonalFactor s) • F.create s,?_⟩
  rw [map_sum]
  funext t
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,Frame.read_create,smul_eq_mul,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  apply div_mul_cancel₀
  cases t with
  | inl => norm_num [diagonalFactor]
  | inr p => simp only [diagonalFactor]; split <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem slot_count : Fintype.card Slots = 324 := by
  rw [Fintype.card_sum,Fintype.card_fin]
  decide +kernel

theorem ground_count (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (comm : Comm V) (dim : finrank ℂ (V.grading 1) = 24) :
    finrank ℂ (ground V) = 196560 := by
  obtain ⟨F⟩ := frame_exists V sr comm dim
  have := V.finrank 2
  have t := F.read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr F.onto,F.kernel,finrank_top,Module.finrank_pi,
    slot_count,all_weight_two V sr hol charge] at t
  omega

#print axioms ground_count
end MonsterRoute.Canonical
