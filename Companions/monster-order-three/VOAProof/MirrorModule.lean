import MirrorExponential

/-! The reflection has a covariant linear lift to every ordinary module.
No simultaneous logarithm or global nilpotence bound is required. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {W : VertexOperatorAlgebra A} (X : OrdVModule W M)

def op (k : ℤ) : A →ₗ[ℂ] End ℂ M where
  toFun v := mode (X.YM v) k
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

theorem zero_action (u v : A) (k : ℤ) (x : M) :
    op X 0 u (op X k v x) - op X k v (op X 0 u x) = op X k (W.smul u 0 v) x := by
  have t := X.jacobi u v x 0 0 k
  rw [finsum_eq_single _ (0:ℤ) (fun i hi => by rw [cbz_zero_left,ite_eq_right hi,mul_zero,zero_smul]),
      finsum_eq_single _ (0:ℤ) (fun i hi => by rw [cbz_zero_left,ite_eq_right hi,zero_smul])] at t
  simp only [cbz_zero_left,ite_true,mul_one,negOnePow,Even.zero,one_smul,zero_add,sub_zero,
    add_zero] at t
  exact t

theorem root_nil (h e : W.grading 1) (z : ℂ) (nz : z ≠ 0) (he : ⁅h,e⁆ = z • e) :
    IsLocNilp (op X 0 e.val) := by
  let D := op X 0 e.val
  have keep (a : ℂ) (v : W.grading 1) : ∀ x ∈ X.weight a, op X 0 v.val x ∈ X.weight a := by
    intro x hx
    have t := mode_mem_weight X v.property hx 0
    rw [Int.cast_one,Int.cast_zero,sub_zero,add_sub_cancel_right] at t
    exact t
  intro x
  have mem : x ∈ ⨆ a, X.weight a := by rw [X.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction X.weight (motive := fun y => ∃ n : ℕ, (D^n) y = 0)
    mem ?_ ⟨0,by simp⟩ ?_
  · intro a y hy
    let _ := X.finrank a
    let E := D.restrict (keep a e)
    let H := (op X 0 h.val).restrict (keep a h)
    have comm : H*E-E*H=z • E := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change op X 0 h.val (D v.val) - D (op X 0 h.val v.val) = z • D v.val
      have eq : W.smul h.val 0 e.val = z • e.val := congrArg Subtype.val he
      unfold D
      rw [zero_action,eq,map_smul,LinearMap.smul_apply]
    obtain ⟨n,hn⟩ := raising_nil H E z nz comm
    have same (k : ℕ) : ((E^k) ⟨y,hy⟩ : X.weight a).val = (D^k) y := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,← ih];rfl
    exact ⟨n,by rw [← same,hn];rfl⟩
  · rintro u v ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,by rw [map_add,pow_apply_eq_zero_of_le hm (le_max_left _ _),
      pow_apply_eq_zero_of_le hn (le_max_right _ _),add_zero]⟩

theorem lift_one (h e : W.grading 1) (z : ℂ) (nz : z ≠ 0) (he : ⁅h,e⁆ = z • e)
    (ln : IsLocNilp (W.zeroMode e.val 1)) (fix : W.zeroMode e.val 1 W.conformalVector = 0) :
    ∃ f : M ≃ₗ[ℂ] M, ∀ u k v, f (op X k u v) = op X k (inner e ln fix u) (f v) := by
  have l := root_nil X h e z nz he
  refine ⟨expEquiv l,fun u k v => flow _ _ ln l (op X k) ?_ u v⟩
  exact fun a b => sub_eq_iff_eq_add.mp (zero_action X e.val a k b)

theorem lift_flip (r : Roots W) (h : W.grading 1) (rh : r.h = h.val) :
    ∃ f : M ≃ₗ[ℂ] M, ∀ u k v, f (op X k u v) = op X k (r.flip u) (f v) := by
  have eh : ⁅r.e,h⁆ = (-2:ℂ) • r.e := Subtype.ext (by have z := r.eh; rw [rh] at z; exact z)
  have bh : ⁅r.b,h⁆ = (2:ℂ) • r.b := Subtype.ext (by have z := r.bh; rw [rh] at z; exact z)
  obtain ⟨f,hf⟩ := lift_one X h r.e 2 (by norm_num)
    (by rw [← lie_skew,eh,neg_smul,neg_neg]) r.ne r.we
  obtain ⟨g,hg⟩ := lift_one X h r.b (-2) (by norm_num)
    (by rw [← lie_skew,bh,neg_smul]) r.nb r.wb
  refine ⟨f.trans (g.trans f),fun u k v => ?_⟩
  simp only [LinearEquiv.trans_apply,hf,hg]
  rfl

#print axioms lift_flip
end MonsterRoute.Reflection.Single
end
