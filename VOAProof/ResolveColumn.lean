import ColumnGrading
import PartialExtension

/-! Resolve a state of W into its first-column components. -/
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


def resolve : B →ₗ[ℂ] T.space ⟨0,T.pos⟩ :=
  LinearMap.pi fun i => (T.rows i).law.takeZero

theorem total (w : B) : ∑ i : Fin n, avg T.z n (T.a^i.val) w = w := by
  rw [Fin.sum_univ_eq_sum_range (fun i => avg T.z n (T.a^i) w)]
  exact avg_total T.pos T.pr T.z w

theorem resolve_injective : Function.Injective T.resolve := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro w hw
  have eq : T.resolve w = 0 := hw
  rw [Submodule.mem_bot,← T.total w]
  refine sum_eq_zero fun i _ => (T.rows i).law.injective _
    (mem.mp (avg_mem T.period (T.nz i) (T.root_eq i) w)) ?_
  rw [(T.rows i).law.project_avg (T.nz i)]
  exact congrArg Subtype.val (congrFun eq i)

theorem resolve_other {i k : Fin n} (ne : i ≠ k) {w : B} (hw : w ∈ part T.z (T.a^k.val)) :
    T.resolve w i = 0 := by
  apply Subtype.ext
  change (T.rows i).L w = 0
  rw [← (T.rows i).law.project_avg (T.nz i),
    avg_other (T.root_eq i) (T.nz i) (T.root_eq k)
      (fun eq => ne (Fin.ext (T.pr.pow_inj i.isLt k.isLt eq.symm))) hw,map_zero]

theorem resolve_surjective : Function.Surjective T.resolve := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro x _
  rw [← T.sum_put x]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : (x i).val ∈ LinearMap.range (T.rows i).L := by
    rw [(T.rows i).law.image]
    exact (x i).property
  obtain ⟨w,hw⟩ := h
  refine ⟨avg T.z n (T.a^i.val) w,?_⟩
  funext k
  rw [put,LinearMap.single_apply]
  by_cases eq : k = i
  · subst k
    rw [Pi.single_eq_same]
    exact Subtype.ext (((T.rows i).law.project_avg (T.nz i) w).trans hw)
  · rw [Pi.single_eq_of_ne eq,T.resolve_other eq (avg_mem T.period (T.nz i) (T.root_eq i) w)]

def firstEquiv : B ≃ₗ[ℂ] T.space ⟨0,T.pos⟩ :=
  LinearEquiv.ofBijective T.resolve ⟨T.resolve_injective,T.resolve_surjective⟩

/-- Averaging the output is the same as projecting the first input
to the charge difference when the second has a known charge. -/
theorem project_difference (i k : Fin n) {w : B} (hw : w ∈ part T.z (T.a^k.val))
    (v : B) (m : ℤ) :
    avg T.z n (T.a^i.val) (W.smul v m w) =
      W.smul (avg T.z n (T.a^i.val/T.a^k.val) v) m w := by
  let L : B →ₗ[ℂ] B :=
    { toFun := fun y => W.smul y m w
      map_add' := fun x y => W.smul_add_left x y m w
      map_smul' := fun c x => W.smul_smul_left c x m w }
  change _ = L (avg T.z n (T.a^i.val/T.a^k.val) v)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul,(T.z^l).map_smul',power hw,W.smul_smul_right,smul_smul,div_pow,
    inv_div,div_eq_mul_inv,mul_comm (((T.a^i.val)^l)⁻¹)]
  rfl

theorem first_single (i k : Fin n) {w : B} (hw : w ∈ part T.z (T.a^k.val))
    (v : B) (q : ℤ) :
    T.first.arrow i k q v (T.resolve w k) = T.resolve (padded W n v q w) i := by
  apply Subtype.ext
  refine Eq.trans (first_column (T.rows i).law (T.rows k).law (T.first.probe i)
    T.period (T.nz i) (T.root_eq i) (T.nz k) (T.root_eq k) T.fx hw
    (avg T.z n (T.a^i.val/T.a^k.val) v) q) ?_
  change _ = (T.rows i).L (padded W n v q w)
  by_cases d : (n:ℤ) ∣ q
  · obtain ⟨m,rfl⟩ := d
    rw [mul_comm (n:ℤ),padded_at T.pos,padded_at T.pos]
    change (T.rows i).L (W.smul _ m w) = (T.rows i).L (W.smul v m w)
    rw [← (T.rows i).law.project_avg (T.nz i) (W.smul v m w),T.project_difference i k hw]
  · rw [padded_off _ d,padded_off _ d,LinearMap.zero_apply]

#print axioms firstEquiv
#print axioms first_single
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
