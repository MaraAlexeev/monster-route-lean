import IsolateRow
import FaithfulVector

/-! Once joint Jacobi holds, every column is irreducible. This uses
branch detection horizontally and single-vector faithfulness vertically. -/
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

theorem on_put (i k : Fin n) (v : B) (q : ℤ) (x : T.cell j k) :
    C.field v q (T.put j k x) i = C.arrow i k q v x := by
  rw [C.field_apply,sum_eq_single k]
  · rw [put,LinearMap.single_apply,Pi.single_eq_same]
  · intro l _ ne
    rw [put,LinearMap.single_apply,Pi.single_eq_of_ne ne,map_zero]
  · simp

theorem pure (i k : Fin n) {v : B} (hv : v ∈ part T.z (T.a^i.val/T.a^k.val))
    (q : ℤ) (x : T.cell j k) :
    C.field v q (T.put j k x) = T.put j i (C.arrow i k q v x) := by
  funext l
  rw [C.on_put,put,LinearMap.single_apply]
  by_cases eq : l = i
  · subst l
    rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne eq]
  have diff : T.a^i.val/T.a^k.val ≠ T.a^l.val/T.a^k.val := fun h =>
    eq (Fin.ext (T.pr.pow_inj l.isLt i.isLt ((div_left_inj' (T.nz k)).mp h.symm)))
  have rt (r : Fin n) : (T.a^r.val/T.a^k.val)^n = 1 := by
    rw [div_pow,T.root_eq,T.root_eq,div_one]
  unfold arrow Reader.charged
  rw [LinearMap.comp_apply,avg_other (rt l) (div_ne_zero (T.nz l) (T.nz k)) (rt i) diff hv,
    map_zero,LinearMap.zero_apply]

theorem fill_cell {S : Submodule ℂ (T.space j)} (stable : C.Stable S)
    (i : Fin n) (x : T.cell j i) (nx : x ≠ 0) (hx : T.put j i x ∈ S) :
    ∀ y, T.put j i y ∈ S := by
  let R := (S.comap (T.put j i)).map (T.cell j i).subtype
  have all : T.cell j i ≤ R := by
    apply (T.rows i).law.row.generate j x.val x.property (fun eq => nx (Subtype.ext eq))
    intro u hu p
    let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g hu⟩
    let y := C.arrow i i (p*n) (e.f v) x
    refine ⟨y,?_,C.fixed_diag i v _ x⟩
    have ph : e.f v ∈ part T.z (T.a^i.val/T.a^i.val) := by
      rw [div_self (T.nz i)]
      exact fixed.mpr (T.fixed_image v)
    have m := stable (e.f v) (p*n) _ hx
    rw [C.pure i i ph] at m
    exact m
  intro y
  obtain ⟨w,hw,eq⟩ := all y.property
  have e : w = y := Subtype.ext eq
  subst w
  exact hw

theorem irreducible (sv : V.IsSimple) (ord : orderOf g = n) (jac : C.JointJacobi)
    (S : Submodule ℂ (T.space j)) (stable : C.Stable S) : S = ⊥ ∨ S = ⊤ := by
  by_cases bot : S = ⊥
  · exact Or.inl bot
  obtain ⟨k,x,nx,hx⟩ := C.isolate sv ord stable bot
  have ne : T.put j k x ≠ 0 := by
    intro eq
    have h := congrFun eq k
    rw [put,LinearMap.single_apply,Pi.single_eq_same] at h
    exact nx h
  right
  apply top_unique
  intro y _
  rw [← T.sum_put y]
  refine S.sum_mem fun i _ => ?_
  have rt : (T.a^i.val/T.a^k.val)^n = 1 := by
    rw [div_pow,T.root_eq,T.root_eq,div_one]
  let _ : NeZero n := ⟨T.pos.ne'⟩
  obtain ⟨l,_,eq⟩ := T.pr.eq_pow_of_pow_eq_one rt
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Branches.every_phase T.sw T.pos T.oz T.pr l)
  rw [eq] at hv
  obtain ⟨q,nq⟩ := faithful_vector (C.asTwist jac) T.pos
    (by rw [pow_right_comm,T.period,one_pow]) T.sw ne nv
  change C.field v q (T.put j k x) ≠ 0 at nq
  rw [C.pure i k hv] at nq
  have m := stable v q _ hx
  rw [C.pure i k hv] at m
  exact C.fill_cell stable i _ (fun h => nq (by rw [h,map_zero])) m _

#print axioms irreducible
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
