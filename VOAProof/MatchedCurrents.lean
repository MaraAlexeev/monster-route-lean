import ChargeRecursion

/-! A lattice identification determines the linear map on all currents.
Its defining property is equality of their eigenvalues on corresponding
highest lines. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module VOA.Moonshine Neighbour
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

namespace Frame
variable (F : Frame V)

theorem recover (u : V.grading 1) : F.current (F.p u) = u := by
  have a (i : Axis) : F.p u (F.d i) = F.b.repr u i := by
    have e : F.p (F.d i) = F.b.coord i := F.b.ext (fun j => by
      rw [F.symm,F.dual,Basis.coord_apply,Basis.repr_self_apply])
    rw [F.symm,e]; rfl
  have b : ∑ i, F.p u (F.b i) • F.d i = u := by
    apply sub_eq_zero.mp
    apply F.detect
    intro j
    simp only [map_sub,map_sum,map_smul,smul_eq_mul,F.dual]
    simp [mul_ite,F.symm u (F.b j)]
  rw [current,Finset.sum_add_distrib,b]
  simp only [a,F.b.sum_repr]
  module

theorem p_current (χ) : F.p (F.current χ) = χ := by
  have := V.finrank 1
  have inj : Function.Injective F.p := Function.LeftInverse.injective F.recover
  obtain ⟨u,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := V.grading 1)).symm).mp inj χ
  rw [F.recover]

def dualCurrent : Dual ℂ (V.grading 1) →ₗ[ℂ] V.grading 1 where
  toFun := F.current
  map_add' := by
    intro x y
    apply Function.LeftInverse.injective F.recover
    rw [map_add,F.p_current,F.p_current,F.p_current]
  map_smul' := by
    intro a x
    apply Function.LeftInverse.injective F.recover
    rw [map_smul,F.p_current,F.p_current,RingHom.id_apply]
end Frame

structure Model (V : VertexOperatorAlgebra A) where
  F : Frame V
  sr : StronglyRational V
  hol : Holomorphic V
  c : V.centralCharge = 24
  e : leech.carrier ≃ₗ[ℤ] ↥(F.chargeGroup sr)
  iso : ∀ x y, F.gram sr hol c (e x) (e y) = leech.form x y
  l : F.LeechLines sr e

theorem model_exists (F : Frame V) (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) : Nonempty (Model V) := by
  obtain ⟨e,h,⟨l⟩⟩ := F.leech_products sr hol c
  exact ⟨⟨F,sr,hol,c,e,h,l⟩⟩

namespace Model
variable (M : Model V) (N : Model W)
abbrev wt (x) := (M.e x).val
abbrev h (x) := M.F.current (M.wt x)
abbrev v := M.l.v

theorem eval (x y) : M.wt y (M.h x) = (leech.form x y : ℂ) := by
  rw [h,wt,wt,M.F.evaluate,← M.F.gram_cast M.sr M.hol M.c,M.iso]

theorem all_weights : Submodule.span ℂ (Set.range M.wt) = ⊤ := by
  have dim : finrank ℂ (V.grading 1) = 24 := by
    rw [finrank_eq_card_basis M.F.b]; simp [Axis]
  apply top_unique
  rw [← charges_span V M.sr M.hol M.c M.F.comm dim]
  apply Submodule.span_mono
  intro χ hχ
  obtain ⟨x,hx⟩ := M.e.surjective ⟨χ,charge_mem V hχ⟩
  exact ⟨x,congrArg Subtype.val hx⟩

theorem all_currents : Submodule.span ℂ (Set.range M.h) = ⊤ := by
  apply top_unique
  intro u _
  have mem : M.F.p u ∈ Submodule.span ℂ (Set.range M.wt) := by rw [M.all_weights]; trivial
  suffices M.F.dualCurrent (M.F.p u) ∈ Submodule.span ℂ (Set.range M.h) by
    rwa [show M.F.dualCurrent (M.F.p u) = u from M.F.recover u] at this
  generalize M.F.p u = ψ at mem ⊢
  induction mem using Submodule.span_induction with
  | mem _ h => obtain ⟨x,rfl⟩ := h; exact Submodule.subset_span (Set.mem_range_self x)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem separates {u v : V.grading 1} (a : ∀ x, M.wt x u = M.wt x v) : u = v := by
  apply sub_eq_zero.mp
  apply M.F.detect
  intro i
  have t : M.F.p (M.F.b i) ∈ Submodule.span ℂ (Set.range M.wt) := by rw [M.all_weights]; trivial
  generalize M.F.p (M.F.b i) = ψ at t ⊢
  induction t using Submodule.span_induction with
  | mem _ h => obtain ⟨x,rfl⟩ := h; rw [map_sub,a,sub_self]
  | zero => rfl
  | add _ _ _ _ g k => rw [LinearMap.add_apply,g,k,add_zero]
  | smul _ _ _ g => rw [LinearMap.smul_apply,g,smul_zero]

theorem match_exists (u : V.grading 1) : ∃ w : W.grading 1, ∀ x, N.wt x w = M.wt x u := by
  have t : u ∈ Submodule.span ℂ (Set.range M.h) := by rw [M.all_currents]; trivial
  induction t using Submodule.span_induction with
  | mem _ h => obtain ⟨y,rfl⟩ := h; exact ⟨N.h y,fun x => (N.eval y x).trans (M.eval y x).symm⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ g k =>
    obtain ⟨u,a⟩ := g
    obtain ⟨v,b⟩ := k
    exact ⟨u+v,by simp only [map_add,a,b,implies_true]⟩
  | smul c _ _ g =>
    obtain ⟨u,a⟩ := g
    exact ⟨c • u,by simp only [map_smul,a,implies_true]⟩

def align : V.grading 1 ≃ₗ[ℂ] W.grading 1 where
  toFun u := (M.match_exists N u).choose
  invFun w := (N.match_exists M w).choose
  left_inv u := M.separates fun x => ((N.match_exists M _).choose_spec x).trans
    ((M.match_exists N u).choose_spec x)
  right_inv w := N.separates fun x => ((M.match_exists N _).choose_spec x).trans
    ((N.match_exists M w).choose_spec x)
  map_add' u v := N.separates fun x => by
    rw [(M.match_exists N _).choose_spec,map_add,map_add,(M.match_exists N u).choose_spec,
      (M.match_exists N v).choose_spec]
  map_smul' a u := N.separates fun x => by
    rw [(M.match_exists N _).choose_spec,map_smul,map_smul,(M.match_exists N u).choose_spec,RingHom.id_apply]

theorem align_eval (x u) : N.wt x (M.align N u) = M.wt x u := (M.match_exists N u).choose_spec x
theorem align_h (x) : M.align N (M.h x) = N.h x :=
  N.separates fun y => by rw [M.align_eval,M.eval,N.eval]
theorem align_pair (u v) : N.F.p (M.align N u) (M.align N v) = M.F.p u v := by
  have t : u ∈ Submodule.span ℂ (Set.range M.h) := by rw [M.all_currents]; trivial
  induction t using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,rfl⟩ := h
    rw [M.align_h,Model.h,Model.h,N.F.p_current,M.F.p_current,M.align_eval]
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add,LinearMap.add_apply,a,b]
  | smul _ _ _ a => simp only [map_smul,LinearMap.smul_apply,a]
end Model
#print axioms Model.align_pair
end MonsterRoute.Canonical
