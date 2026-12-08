import VacuumReturn
import ColumnGrading

/-! The vacuum coefficient identifies the original cell with the
entire ordinary phase in its column. -/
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

abbrev baseIndex : Fin n := ⟨0,T.pos⟩

def output (j : Fin n) : T.cell j T.baseIndex →ₗ[ℂ] A :=
  (vacuumMap (T.rows T.baseIndex).Z).comp (T.cell j T.baseIndex).subtype

theorem vacuum_phase : W.vacuum ∈ part T.z (T.a^T.baseIndex.val)⁻¹ := by
  change W.vacuum ∈ part T.z (T.a^0)⁻¹
  rw [pow_zero,inv_one]
  exact fixed.mpr T.z.map_vacuum

theorem output_injective (j : Fin n) : Function.Injective (T.output j) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra ne
  obtain ⟨t,live⟩ := (T.rows T.baseIndex).law.live j W.vacuum T.vacuum_phase
    T.sw.vacuum_ne_zero x.val x.property (fun eq => ne (Subtype.ext eq))
  by_cases eq : t = -1
  · subst t
    exact live hx
  exact live (vacuum_vanish _ t eq _)

theorem output_phase (x : T.cell j T.baseIndex) :
    T.output j x ∈ part g (Fractional.root n ^ j.val) := by
  by_cases eq : T.output j x = 0
  · rw [eq]
    exact Submodule.zero_mem _
  have pr := Fractional.primitive T.pos
  exact ((T.rows T.baseIndex).law.support _
    (pow_ne_zero j.val (pr.ne_zero T.pos.ne')) (by rw [pow_right_comm,pr.pow_eq_one,one_pow])
    _ T.vacuum_phase _ (End.mem_eigenspace_iff.mp x.property) (-1) eq).1

theorem output_range (sv : V.IsSimple) (j : Fin n) :
    LinearMap.range (T.output j) = part g (Fractional.root n ^ j.val) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact T.output_phase x
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((T.rows T.baseIndex).law.row.live j)
  let y : T.cell j T.baseIndex := ⟨x,hx⟩
  have ny : T.output j y ≠ 0 :=
    fun eq => nx (congrArg Subtype.val (T.output_injective j (eq.trans (map_zero _).symm)))
  rw [← one_mul (Fractional.root n ^ j.val)]
  apply phase_span sv T.pos T.per one_ne_zero
    (pow_ne_zero j.val ((Fractional.primitive T.pos).ne_zero T.pos.ne')) (one_pow n)
    (T.output_phase y) ny
  intro u hu p
  let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g (fixed.mp hu)⟩
  refine ⟨⟨_,fixed_piece (pos := T.pos) (T.rows T.baseIndex).law.row v p hx⟩,?_⟩
  exact (vacuum_commute (T.rows T.baseIndex).Z v p x).symm

theorem output_weight {h} (x : T.cell j T.baseIndex)
    (hx : x.val ∈ (T.rows T.baseIndex).X.twist.weight h) :
    T.output j x ∈ adjWeight V h := by
  have w := return_weight (T.rows T.baseIndex).Z W.vacuum_mem hx (-1)
  simp only [Int.cast_zero,zero_add,sub_neg_eq_add,add_sub_cancel_right] at w
  exact w

#print axioms output_injective
#print axioms output_range
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
