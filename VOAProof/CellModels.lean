import ColumnCells
import VOA.Modules.OrdSubmodule

/-! The actual cells are irreducible lowest-weight modules over the
common fixed algebra. Their structure is inherited from the sample. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical
open Fractional.Recovery
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem low_coset {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {D : VertexOperatorAlgebra A} (N : OrdVModule D M) (a : ℂ)
    (realized : ∃ w, N.weight w ≠ ⊥)
    (coset : ∀ w, N.weight w ≠ ⊥ → ∃ k : ℤ, w = a+k) :
    ∃ w, IsLowestWeight N w ∧ N.weight w ≠ ⊥ := by
  obtain ⟨w,t⟩ := realized
  obtain ⟨k,rfl⟩ := coset w t
  obtain ⟨b,h⟩ := N.boundedBelow
  obtain ⟨l,u,v⟩ := Int.exists_least_of_bdd (P := fun i : ℤ => N.weight (a+i) ≠ ⊥) (by
    refine ⟨⌊b-a.re⌋,fun i hi => ?_⟩
    have q := h _ hi
    simp only [Complex.add_re,Complex.intCast_re] at q
    exact_mod_cast (show (⌊b-a.re⌋:ℤ) ≤ (i:ℝ) from
      (Int.floor_le _).trans (by linarith))) ⟨k,t⟩
  refine ⟨_,fun x hx => ?_,u⟩
  obtain ⟨m,rfl⟩ := coset x hx
  have z := v m hx
  refine ⟨(m-l).toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  ring

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n}

namespace Column
variable (K : T.Column j) (i : Fin n)

def invariant : WeakModule.Submodule' (fixedRow (T.rows i).X T.pos).toWeakModule where
  carrier := T.cell j i
  act_mem := by
    intro u k x h
    change mode (restrictedY (T.rows i).X u) k x ∈ _
    rw [restricted_mode,← K.fixed_diag i u _ ⟨x,h⟩]
    exact Subtype.property _

def ordinary : OrdVModule (fixedTheory g) (T.cell j i) :=
  (fixedRow (T.rows i).X T.pos).submodule (K.invariant i)

omit [NeZero n] in
theorem occupied : ∃ x : T.cell j i, x ≠ 0 := by
  obtain ⟨x,h,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((T.rows i).law.row.live j)
  exact ⟨⟨x,h⟩,fun z => nx (congrArg Subtype.val z)⟩

theorem lowest : ∃ w, IsLowestWeight (K.ordinary i) w ∧ (K.ordinary i).weight w ≠ ⊥ := by
  apply low_coset _ ((i.val:ℂ)*j.val/n)
  · by_contra! h
    obtain ⟨x,nx⟩ := occupied (T:=T) (j:=j) i
    apply nx
    refine T.by_cell i (fun y => y = 0) ?_ (by intros;subst_vars;simp) x
    intro a y hy
    exact (h a).le (show y ∈ (K.ordinary i).weight a from hy)
  · intro w h
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact (T.rows i).law.row.weight j w x.val hx x.property (fun z => nx (Subtype.ext z))

def actual : LWModule (fixedTheory g) where
  carrier := T.cell j i
  isMod := K.ordinary i
  h := (K.lowest i).choose
  isLow := (K.lowest i).choose_spec.1
  realized := (K.lowest i).choose_spec.2

theorem simple : (K.actual i).IsIrreducibleLW := by
  obtain ⟨a,ha⟩ := occupied (T:=T) (j:=j) i
  refine ⟨⟨a,0,ha⟩,fun S => or_iff_not_imp_left.mpr (fun ne => top_unique ?_)⟩
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let R := Submodule.map (T.cell j i).subtype S.carrier
  have z := (T.rows i).law.row.generate j x.val x.property (fun w => nx (Subtype.ext w)) R
    (by
      intro u hu l
      let v := (⟨u,fixed_mem g hu⟩ : (orbifold (Subgroup.zpowers g)).carrier)
      refine ⟨_,S.act_mem v l hx,?_⟩
      change mode (restrictedY (T.rows i).X v) l x.val = _
      rw [restricted_mode])
  intro y _
  obtain ⟨b,hb,t⟩ := z y.property
  exact (show b=y from Subtype.ext t) ▸ hb

def actualCells : Cells T j K.actual where
  equiv := fun _ => LinearEquiv.refl ℂ _
  act := fun _ _ _ _ => rfl

#print axioms simple
#print axioms actualCells
end Column
end MonsterRoute.PowerSectors.Desc.ReturnGrid
