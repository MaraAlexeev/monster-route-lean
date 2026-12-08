import BackProjection
import ColumnSpectrum

/-! Passing the joint identities gives the actual reverse cyclic
move, including selection at non-generator powers. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

namespace Column
variable {T} (C : T.Column j)

theorem reverse_sector (sv : V.IsSimple) (ord : orderOf g = n) (hn : 1 < n)
    (positive : PositiveRows T) (hc : 0 < C.c) (lt : C.c < n) (jac : C.JointJacobi) :
    Sector n C.c T.back g (T.a^C.c) := by
  have ne : j.val ≠ 0 := by
    intro eq
    have h := C.align
    rw [eq,pow_zero] at h
    exact T.pr.pow_ne_one_of_pos_of_lt hc.ne' lt h
  obtain ⟨L,eq⟩ := T.lift_projection sv j
  let b := Fractional.root n ^ j.val
  have nz : b ≠ 0 := pow_ne_zero _ ((Fractional.primitive T.pos).ne_zero T.pos.ne')
  let P := (T.put j T.baseIndex).comp L
  have onto (y : T.cell j T.baseIndex) : L (T.output j y) = y := by
    apply T.output_injective j
    rw [eq,avg_self T.pos nz (T.output_phase y)]
  have im : LinearMap.range P = T.original j := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨L x,rfl⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨T.output j y,by rw [LinearMap.comp_apply,onto]⟩
  have left (x : A) : T.output j (P x T.baseIndex) = avg g n b x := by
    rw [LinearMap.comp_apply,put,LinearMap.single_apply,Pi.single_eq_same]
    exact eq x
  have inj (x : A) (hx : g x = b • x) (zero : P x = 0) : x = 0 := by
    have h := left x
    rw [zero,avg_self T.pos nz (mem.mpr hx)] at h
    exact h.symm.trans (map_zero _)
  rw [C.align]
  refine ⟨T.space j,inferInstance,inferInstance,C.asTwist jac,P,C.irreducible sv ord jac,
    T.lowest positive ne,C.projection_action L eq,?_,inj,?_,im.le.trans (T.original_integral j),
    im.symm ▸ C.selected hn jac⟩
  · intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_smul]
    apply congrArg (T.put j T.baseIndex)
    apply T.output_injective j
    have h := average_power (z := g) b n 1 x
    rw [pow_one] at h
    rw [eq,map_smul,eq,← h]
    exact mem.mp (avg_mem T.per nz
      (by unfold b; rw [pow_right_comm,(Fractional.primitive T.pos).pow_eq_one,one_pow]) x)
  · obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Branches.every_phase sv T.pos ord (Fractional.primitive T.pos) j.val)
    exact ⟨x,mem.mp hx,fun zero => nx (inj x (mem.mp hx) zero)⟩

end Column

theorem aligned (d : ℕ) : ∃ j : Fin n, T.a^d = Fractional.root n ^ j.val := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  obtain ⟨i,lt,eq⟩ := (Fractional.primitive T.pos).eq_pow_of_pow_eq_one
    (show (T.a^d)^n = 1 by rw [pow_right_comm,T.pr.pow_eq_one,one_pow])
  exact ⟨⟨i,lt⟩,eq.symm⟩

def atPower (d : ℕ) := T.columnOf (T.aligned d).choose d (T.aligned d).choose_spec

theorem reverse_move (sv : V.IsSimple) (ord : orderOf g = n) (hn : 1 < n)
    (positive : PositiveRows T)
    (joint : ∀ d : ℕ, 0 < d → d < n → (T.atPower d).JointJacobi) :
    Cyclic n T.back := by
  refine ⟨hn,T.oz,g,T.a,T.pr,ord,T.back_image,fun d hd lt => ?_⟩
  exact (T.atPower d).reverse_sector sv ord hn positive hd lt (joint d hd lt)

theorem reverse_reduction (sv : StronglyRational V) (sw : StronglyRational W) (cy : Cyclic n e) :
    ∃ T : ReturnGrid e n, PositiveRows T ∧
      ((∀ d : ℕ, 0 < d → d < n → (T.atPower d).JointJacobi) → Cyclic n T.back) := by
  obtain ⟨T,positive⟩ := positive_rows sv sw cy
  exact ⟨T,positive,T.reverse_move sv.simple cy.2.1 cy.1 positive⟩

#print axioms Column.reverse_sector
#print axioms reverse_reduction
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
