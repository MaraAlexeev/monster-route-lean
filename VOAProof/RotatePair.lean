import InverseRows
import ShortPhases

/-! Once the inverse pairing respects the two lifts on a single
nonzero input, simplicity propagates the equality to the whole row. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {t : Sample (g^j) n} {a : End ℂ t.carrier}
    {z : Aut W} {b : ℂ} {e : ExtendsFixed g W}
    {F : InvariantForm V} {Q : InvariantForm W}
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "R" => (along e)

theorem divided_turn (g : Aut V) (l : ℕ) (u : A) : H V l (g u) = g (H V l u) := by
  have h : (V.L 1 ^ l) (g u) = g ((V.L 1 ^ l) u) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',End.mul_apply,End.mul_apply,ih]
      change V.smul V.conformalVector (1+1) _ = g (V.smul V.conformalVector (1+1) _)
      rw [g.map_smul',g.map_omega]
  rw [H,LinearMap.smul_apply,LinearMap.smul_apply,h,map_smul]

theorem rotate_pair (D : Identification s t) (per : g^n = 1) (rs : Row s r) (rt : Row t a)
    {y} (ny : y ≠ 0) (start : ∀ x, pair X (D.iso (a y)) (r x) = pair X (D.iso y) x) :
    ∀ v x, pair X (D.iso (a v)) (r x) = pair X (D.iso v) x := by
  let S : Submodule ℂ t.carrier :=
    { carrier := {v | ∀ x, pair X (D.iso (a v)) (r x) = pair X (D.iso v) x}
      zero_mem' := by intro x;simp
      add_mem' := by intro v w h k x; simp only [map_add,LinearMap.add_apply,h x,k x]
      smul_mem' := by intro c v h x; simp only [map_smul,LinearMap.smul_apply,h x] }
  have pi : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  have stable (u k v) (hv : v ∈ S) : t.twist.YM u k v ∈ S := by
    refine DoubleCover.by_grade V (fun w => t.twist.YM w k v ∈ S) ?_ ?_ u
    · intro p w hw x
      rw [rt.lift.act,D.intertwine,D.intertwine,
        adjoint X s.twist pi rfl _ _ (g.map_grading hw) _ (p.toNat+1) (by omega),
        adjoint X s.twist pi rfl _ _ hw _ (p.toNat+1) (by omega)]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      rw [divided_turn,← rs.lift.act]
      exact hv _
    intro v w h e
    rw [map_add,Pi.add_apply,LinearMap.add_apply]
    exact S.add_mem h e
  have top : S = ⊤ := (t.simple S stable).resolve_left (fun h => ny
    (show y ∈ (⊥ : Submodule ℂ t.carrier) from h ▸ (show y ∈ S from start)))
  exact fun v => (show v ∈ S by rw [top];trivial)

omit [NeZero n] in
theorem axis_cycle (rs : Row s r) (x : s.carrier) : projects r n 1 (r x) = projects r n 1 x := by
  have eq (l : ℕ) : (r^l) (r x) = r ((r^l) x) := by
    rw [← End.mul_apply,← End.mul_apply,← pow_succ,← pow_succ']
  refine Eq.trans ?_ (fixed_average rs x)
  simp only [apply_proj,map_smul,map_sum,eq]

theorem opposite_phases (D : Identification s t) (per : g^n = 1) (rs : Row s r) (rt : Row t a)
    {v} (nv : v ≠ 0) (start : ∀ x, pair X (D.iso (a v)) (r x) = pair X (D.iso v) x)
    {b c : ℂ} {x y} (hx : r x = b • x) (hy : a y = c • y)
    (live : pair X (D.iso y) x ≠ 0) : c*b = 1 := by
  have h := rotate_pair D per rs rt nv start y x
  rw [hx,hy,map_smul D.iso,map_smul (pair X),LinearMap.smul_apply,map_smul,smul_smul,smul_eq_mul] at h
  exact mul_right_cancel₀ live (h.trans (one_mul _).symm)

#print axioms rotate_pair
#print axioms opposite_phases
end MonsterRoute.Opposite
end
